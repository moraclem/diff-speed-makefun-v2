;; WASM Myers core for makefun-diff (written by hand in this session).
;; diff(n, m, aPtr, bPtr, outPtr) -> run count, or -1 on failure.
;; A/B are int32 line-id arrays in linear memory. Runs are written at outPtr
;; as (kind i32, count i32) pairs, kind 0=KEEP 1=DEL 2=INS.
;;
;; Memory layout (all offsets are bytes; initial memory is 1312 pages):
;;   texts ......... 0 .. 4M        old text at 0, new text right after it
;;   OLD_STARTS .... 4194304 (4M)   old line starts, n+1 i32 (sentinel = len)
;;   NEW_STARTS .... 4456448 (4.5M) new line starts, m+1 i32
;;   A ids ......... 4718592        old line ids, n i32
;;   B ids ......... 4980736        new line ids, m i32
;;   HTABLE ........ 5242880 (5M)   262144 entries x 16B (hash, ptr, len, id+1)
;;   OUT_RUNS ...... 9437184 (9M)   Myers runs, (kind,count) pairs
;;   RUNS_FULL ..... 10485760 (10M) full runs with prefix/suffix, pairs
;;   CHANGES ....... 10616832       change groups, (o,p,dels,ins) x 16B
;;   PATCH ......... 12582912 (12M) rendered patch bytes, up to PATCH_END
;;   VBASE ......... 16777216 (16M) Myers V snapshots, level d at +4*d*d
;; The V region grows past the initial memory as D grows; $myers grows it in
;; 256-page steps and returns -1 (JS fallback) if D exceeds 10000 or a grow
;; fails. run_case returns -1 the same way for oversized inputs.
;;
;; Semantics mirror the reference exactly: deletion wins ties, no edge
;; pruning, a move past either text's end is no candidate.
(module
  (memory (export "memory") 1312)
  (global $VBASE i32 (i32.const 16777216))
  (global $PATCH i32 (i32.const 12582912))
  (global $PATCH_END i32 (i32.const 16777216))
  (global $HT_BASE i32 (i32.const 5242880))
  (global $HT_MASK i32 (i32.const 262143))
  (global $g_nextId (mut i32) (i32.const 0))
  (global $g_dst (mut i32) (i32.const 0))
  (global $g_fail (mut i32) (i32.const 0))
  (global $g_rf (mut i32) (i32.const 0))
  (global $g_out (mut i32) (i32.const 0))
  (global $g_rc (mut i32) (i32.const 0))

  ;; push one (kind,count) run onto the output, merging with the previous.
  (func $push (param $kind i32) (param $count i32)
    (local $at i32)
    (if (i32.le_s (local.get $count) (i32.const 0)) (then (return)))
    (if (i32.gt_s (global.get $g_rc) (i32.const 0))
      (then
        (local.set $at (i32.add (global.get $g_out)
          (i32.mul (i32.sub (global.get $g_rc) (i32.const 1)) (i32.const 8))))
        (if (i32.eq (i32.load (local.get $at)) (local.get $kind))
          (then
            (i32.store (i32.add (local.get $at) (i32.const 4))
              (i32.add (i32.load (i32.add (local.get $at) (i32.const 4))) (local.get $count)))
            (return)))))
    (local.set $at (i32.add (global.get $g_out) (i32.mul (global.get $g_rc) (i32.const 8))))
    (i32.store (local.get $at) (local.get $kind))
    (i32.store (i32.add (local.get $at) (i32.const 4)) (local.get $count))
    (global.set $g_rc (i32.add (global.get $g_rc) (i32.const 1))))

  (func $myers
    (param $n i32) (param $m i32) (param $a i32) (param $b i32) (param $out i32)
    (result i32)
    (local $d i32) (local $k i32) (local $x i32) (local $y i32)
    (local $D i32) (local $kD i32)
    (local $vk1 i32) (local $vk1p i32) (local $delOk i32) (local $insOk i32)
    (local $xx i32) (local $ch i32)
    (local $base i32) (local $pbase i32) (local $pi i32)
    (local $pk i32) (local $xm i32)
    (local $need i32) (local $have i32) (local $grow i32)
    (local $vcur i32) (local $pins i32) (local $carry i32)
    (local $i i32) (local $j i32) (local $t0 i32) (local $t1 i32) (local $t2 i32) (local $t3 i32)

    (global.set $g_out (local.get $out))
    (global.set $g_rc (i32.const 0))

    ;; ---- d = 0 snake ----
    (local.set $x (i32.const 0))
    (block $s0
      (loop $l0
        (br_if $s0 (i32.ge_u (local.get $x) (local.get $n)))
        (br_if $s0 (i32.ge_u (local.get $x) (local.get $m)))
        (br_if $s0 (i32.ne
          (i32.load (i32.add (local.get $a) (i32.shl (local.get $x) (i32.const 2))))
          (i32.load (i32.add (local.get $b) (i32.shl (local.get $x) (i32.const 2))))))
        (local.set $x (i32.add (local.get $x) (i32.const 1)))
        (br $l0)))
    (i32.store (global.get $VBASE) (local.get $x))
    (local.set $D (i32.const -1))
    (block $fwd
      (if (i32.and (i32.ge_u (local.get $x) (local.get $n)) (i32.ge_u (local.get $x) (local.get $m)))
        (then (local.set $D (i32.const 0)) (local.set $kD (i32.const 0)) (br $fwd)))
      (local.set $d (i32.const 1))
      (block $outer
        (loop $dloop
          (br_if $outer (i32.gt_u (local.get $d) (i32.add (local.get $n) (local.get $m))))
          (if (i32.gt_u (local.get $d) (i32.const 10000)) (then (return (i32.const -1))))
          ;; ensure V capacity for level d: need = VBASE + 4*(d+1)^2
          (local.set $need (i32.add (global.get $VBASE)
            (i32.mul (i32.const 4)
              (i32.mul (i32.add (local.get $d) (i32.const 1)) (i32.add (local.get $d) (i32.const 1))))))
          (local.set $have (i32.mul (memory.size) (i32.const 65536)))
          (if (i32.gt_u (local.get $need) (local.get $have))
            (then
              (local.set $grow (i32.add (i32.const 256)
                (i32.div_u (i32.sub (local.get $need) (local.get $have)) (i32.const 65536))))
              (if (i32.eq (memory.grow (local.get $grow)) (i32.const -1))
                (then (return (i32.const -1))))))
          (local.set $base (i32.mul (local.get $d) (local.get $d)))
          (local.set $pbase (i32.mul (i32.sub (local.get $d) (i32.const 1)) (i32.sub (local.get $d) (i32.const 1))))
          ;; running pointers: vcur -> V[d][k] slot, pins -> V[d-1][k+1] slot
          (local.set $vcur (i32.add (global.get $VBASE) (i32.shl (local.get $base) (i32.const 2))))
          (local.set $pins (i32.add (global.get $VBASE) (i32.shl (local.get $pbase) (i32.const 2))))
          ;; k = -d: insertion only; ins source V[d-1][-d+1] at *pins
          (local.set $vk1p (i32.load (local.get $pins)))
          (local.set $carry (local.get $vk1p))
          (local.set $insOk (i32.and
            (i32.ge_s (local.get $vk1p) (i32.const 0))
            (i32.lt_s (i32.sub (local.get $vk1p) (i32.add (i32.sub (i32.const 0) (local.get $d)) (i32.const 1))) (local.get $m))))
          (if (local.get $insOk)
            (then
              (local.set $xx (local.get $vk1p))
              (local.set $y (i32.sub (local.get $xx) (i32.sub (i32.const 0) (local.get $d))))
              (block $sn0
                (loop $snl0
                  (br_if $sn0 (i32.ge_u (local.get $xx) (local.get $n)))
                  (br_if $sn0 (i32.ge_u (local.get $y) (local.get $m)))
                  (br_if $sn0 (i32.ne
                    (i32.load (i32.add (local.get $a) (i32.shl (local.get $xx) (i32.const 2))))
                    (i32.load (i32.add (local.get $b) (i32.shl (local.get $y) (i32.const 2))))))
                  (local.set $xx (i32.add (local.get $xx) (i32.const 1)))
                  (local.set $y (i32.add (local.get $y) (i32.const 1)))
                  (br $snl0)))
              (i32.store (local.get $vcur) (local.get $xx))
              (if (i32.and (i32.ge_u (local.get $xx) (local.get $n)) (i32.ge_u (local.get $y) (local.get $m)))
                (then (local.set $D (local.get $d)) (local.set $kD (i32.sub (i32.const 0) (local.get $d))) (br $fwd))))
            (else (i32.store (local.get $vcur) (i32.const -1))))
          (local.set $vcur (i32.add (local.get $vcur) (i32.const 8)))
          (local.set $pins (i32.add (local.get $pins) (i32.const 8)))
          ;; interior k from -d+2 to d-2 step 2
          (local.set $k (i32.add (i32.sub (i32.const 0) (local.get $d)) (i32.const 2)))
          (block $kdone
            (loop $kloop
              (br_if $kdone (i32.gt_s (local.get $k) (i32.sub (local.get $d) (i32.const 2))))
              (local.set $vk1 (local.get $carry))
              (local.set $vk1p (i32.load (local.get $pins)))
              (local.set $carry (local.get $vk1p))
              (local.set $delOk (i32.and
                (i32.ge_s (local.get $vk1) (i32.const 0))
                (i32.lt_u (local.get $vk1) (local.get $n))))
              (local.set $insOk (i32.and
                (i32.ge_s (local.get $vk1p) (i32.const 0))
                (i32.lt_s (i32.sub (local.get $vk1p) (i32.add (local.get $k) (i32.const 1))) (local.get $m))))
              (if (i32.or (local.get $delOk) (local.get $insOk))
                (then
                  (local.set $xx (select (i32.add (local.get $vk1) (i32.const 1)) (local.get $vk1p)
                    (i32.and (local.get $delOk)
                      (i32.or (i32.eqz (local.get $insOk))
                        (i32.ge_s (i32.add (local.get $vk1) (i32.const 1)) (local.get $vk1p))))))
                  (local.set $y (i32.sub (local.get $xx) (local.get $k)))
                  (block $sn
                    (loop $snl
                      (br_if $sn (i32.ge_u (local.get $xx) (local.get $n)))
                      (br_if $sn (i32.ge_u (local.get $y) (local.get $m)))
                      (br_if $sn (i32.ne
                        (i32.load (i32.add (local.get $a) (i32.shl (local.get $xx) (i32.const 2))))
                        (i32.load (i32.add (local.get $b) (i32.shl (local.get $y) (i32.const 2))))))
                      (local.set $xx (i32.add (local.get $xx) (i32.const 1)))
                      (local.set $y (i32.add (local.get $y) (i32.const 1)))
                      (br $snl)))
                  (i32.store (local.get $vcur) (local.get $xx))
                  (if (i32.and (i32.ge_u (local.get $xx) (local.get $n)) (i32.ge_u (local.get $y) (local.get $m)))
                    (then (local.set $D (local.get $d)) (local.set $kD (local.get $k)) (br $fwd))))
                (else (i32.store (local.get $vcur) (i32.const -1))))
              (local.set $vcur (i32.add (local.get $vcur) (i32.const 8)))
              (local.set $pins (i32.add (local.get $pins) (i32.const 8)))
              (local.set $k (i32.add (local.get $k) (i32.const 2)))
              (br $kloop)))
          ;; k = d: deletion only; del source V[d-1][d-1] is the carry
          (local.set $vk1 (local.get $carry))
          (local.set $delOk (i32.and
            (i32.ge_s (local.get $vk1) (i32.const 0))
            (i32.lt_u (local.get $vk1) (local.get $n))))
          (if (local.get $delOk)
            (then
              (local.set $xx (i32.add (local.get $vk1) (i32.const 1)))
              (local.set $y (i32.sub (local.get $xx) (local.get $d)))
              (block $sn1
                (loop $snl1
                  (br_if $sn1 (i32.ge_u (local.get $xx) (local.get $n)))
                  (br_if $sn1 (i32.ge_u (local.get $y) (local.get $m)))
                  (br_if $sn1 (i32.ne
                    (i32.load (i32.add (local.get $a) (i32.shl (local.get $xx) (i32.const 2))))
                    (i32.load (i32.add (local.get $b) (i32.shl (local.get $y) (i32.const 2))))))
                  (local.set $xx (i32.add (local.get $xx) (i32.const 1)))
                  (local.set $y (i32.add (local.get $y) (i32.const 1)))
                  (br $snl1)))
              (i32.store (local.get $vcur) (local.get $xx))
              (if (i32.and (i32.ge_u (local.get $xx) (local.get $n)) (i32.ge_u (local.get $y) (local.get $m)))
                (then (local.set $D (local.get $d)) (local.set $kD (local.get $d)) (br $fwd))))
            (else (i32.store (local.get $vcur) (i32.const -1))))
          (local.set $d (i32.add (local.get $d) (i32.const 1)))
          (br $dloop))))
    (if (i32.lt_s (local.get $D) (i32.const 0)) (then (return (i32.const -1))))

    ;; ---- backtrack ----
    (local.set $d (local.get $D))
    (local.set $k (local.get $kD))
    (local.set $x (i32.load (i32.add (global.get $VBASE)
      (i32.shl (i32.add (i32.add (i32.mul (local.get $D) (local.get $D)) (local.get $kD)) (local.get $D)) (i32.const 2)))))
    (block $bt
      (loop $btloop
        (br_if $bt (i32.eqz (local.get $d)))
        (local.set $pbase (i32.mul (i32.sub (local.get $d) (i32.const 1)) (i32.sub (local.get $d) (i32.const 1))))
        (local.set $pi (i32.add (i32.add (local.get $pbase) (local.get $k)) (local.get $d)))
        (local.set $vk1 (i32.const -1))
        (if (i32.ge_s (local.get $k) (i32.sub (i32.const 2) (local.get $d)))
          (then (local.set $vk1 (i32.load (i32.add (global.get $VBASE)
            (i32.shl (i32.sub (local.get $pi) (i32.const 2)) (i32.const 2)))))))
        (local.set $delOk (i32.and
          (i32.ge_s (local.get $vk1) (i32.const 0))
          (i32.lt_u (local.get $vk1) (local.get $n))))
        (local.set $vk1p (i32.const -1))
        (if (i32.le_s (local.get $k) (i32.sub (local.get $d) (i32.const 2)))
          (then (local.set $vk1p (i32.load (i32.add (global.get $VBASE)
            (i32.shl (local.get $pi) (i32.const 2)))))))
        (local.set $insOk (i32.and
          (i32.ge_s (local.get $vk1p) (i32.const 0))
          (i32.lt_s (i32.sub (local.get $vk1p) (i32.add (local.get $k) (i32.const 1))) (local.get $m))))
        (if (i32.and (local.get $delOk)
              (i32.or (i32.eqz (local.get $insOk))
                (i32.ge_s (i32.add (local.get $vk1) (i32.const 1)) (local.get $vk1p))))
          (then
            (local.set $pk (i32.sub (local.get $k) (i32.const 1)))
            (local.set $xm (i32.add (local.get $vk1) (i32.const 1)))
            (local.set $ch (i32.const 1)))
          (else
            (local.set $pk (i32.add (local.get $k) (i32.const 1)))
            (local.set $xm (local.get $vk1p))
            (local.set $ch (i32.const 2))))
        (call $push (i32.const 0) (i32.sub (local.get $x) (local.get $xm)))
        (call $push (local.get $ch) (i32.const 1))
        (local.set $x (i32.load (i32.add (global.get $VBASE)
          (i32.shl (i32.add (i32.add (local.get $pbase) (local.get $pk)) (i32.sub (local.get $d) (i32.const 1))) (i32.const 2)))))
        (local.set $k (local.get $pk))
        (local.set $d (i32.sub (local.get $d) (i32.const 1)))
        (br $btloop)))
    (call $push (i32.const 0) (local.get $x))

    ;; ---- reverse the runs in place ----
    (local.set $i (i32.const 0))
    (local.set $j (i32.sub (global.get $g_rc) (i32.const 1)))
    (block $rev
      (loop $revl
        (br_if $rev (i32.ge_s (local.get $i) (local.get $j)))
        (local.set $t0 (i32.load (i32.add (local.get $out) (i32.mul (local.get $i) (i32.const 8)))))
        (local.set $t1 (i32.load (i32.add (i32.add (local.get $out) (i32.mul (local.get $i) (i32.const 8))) (i32.const 4))))
        (local.set $t2 (i32.load (i32.add (local.get $out) (i32.mul (local.get $j) (i32.const 8)))))
        (local.set $t3 (i32.load (i32.add (i32.add (local.get $out) (i32.mul (local.get $j) (i32.const 8))) (i32.const 4))))
        (i32.store (i32.add (local.get $out) (i32.mul (local.get $i) (i32.const 8))) (local.get $t2))
        (i32.store (i32.add (i32.add (local.get $out) (i32.mul (local.get $i) (i32.const 8))) (i32.const 4)) (local.get $t3))
        (i32.store (i32.add (local.get $out) (i32.mul (local.get $j) (i32.const 8))) (local.get $t0))
        (i32.store (i32.add (i32.add (local.get $out) (i32.mul (local.get $j) (i32.const 8))) (i32.const 4)) (local.get $t1))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (local.set $j (i32.sub (local.get $j) (i32.const 1)))
        (br $revl)))
    (global.get $g_rc))

  ;; ---- line hashing / interning ----
  (func $hash (param $p i32) (param $len i32) (result i32)
    (local $h i32) (local $i i32)
    (local.set $h (i32.const 2166136261))
    (local.set $i (i32.const 0))
    (block $d (loop $l
      (br_if $d (i32.ge_u (local.get $i) (local.get $len)))
      (local.set $h (i32.xor (local.get $h) (i32.load8_u (i32.add (local.get $p) (local.get $i)))))
      (local.set $h (i32.mul (local.get $h) (i32.const 16777619)))
      (local.set $i (i32.add (local.get $i) (i32.const 1)))
      (br $l)))
    (local.set $h (i32.xor (local.get $h) (local.get $len)))
    (local.set $h (i32.mul (local.get $h) (i32.const 16777619)))
    (local.get $h))

  (func $bytesEq (param $p1 i32) (param $p2 i32) (param $len i32) (result i32)
    (local $i i32)
    (local.set $i (i32.const 0))
    (block $d (loop $l
      (br_if $d (i32.ge_u (local.get $i) (local.get $len)))
      (if (i32.ne (i32.load8_u (i32.add (local.get $p1) (local.get $i))) (i32.load8_u (i32.add (local.get $p2) (local.get $i))))
        (then (return (i32.const 0))))
      (local.set $i (i32.add (local.get $i) (i32.const 1)))
      (br $l)))
    (i32.const 1))

  ;; intern one line (bytes at p, length len, hash h); returns its id.
  (func $intern (param $p i32) (param $len i32) (param $h i32) (result i32)
    (local $idx i32) (local $e i32) (local $idp1 i32)
    (local.set $idx (i32.and (local.get $h) (global.get $HT_MASK)))
    (loop $probe
      (local.set $e (i32.add (global.get $HT_BASE) (i32.shl (local.get $idx) (i32.const 4))))
      (local.set $idp1 (i32.load (i32.add (local.get $e) (i32.const 12))))
      (if (i32.eqz (local.get $idp1))
        (then
          (i32.store (local.get $e) (local.get $h))
          (i32.store (i32.add (local.get $e) (i32.const 4)) (local.get $p))
          (i32.store (i32.add (local.get $e) (i32.const 8)) (local.get $len))
          (local.set $idp1 (i32.add (global.get $g_nextId) (i32.const 1)))
          (i32.store (i32.add (local.get $e) (i32.const 12)) (local.get $idp1))
          (global.set $g_nextId (i32.add (global.get $g_nextId) (i32.const 1)))
          (return (i32.sub (local.get $idp1) (i32.const 1)))))
      (if (i32.and (i32.eq (i32.load (local.get $e)) (local.get $h))
                   (i32.eq (i32.load (i32.add (local.get $e) (i32.const 8))) (local.get $len)))
        (then
          (if (call $bytesEq (local.get $p) (i32.load (i32.add (local.get $e) (i32.const 4))) (local.get $len))
            (then (return (i32.sub (local.get $idp1) (i32.const 1)))))))
      (local.set $idx (i32.and (i32.add (local.get $idx) (i32.const 1)) (global.get $HT_MASK)))
      (br $probe))
    (unreachable))

  ;; tokenize text bytes into line-start offsets; returns line count.
  ;; starts[0..count] written, starts[count] = text length (sentinel).
  (func $tokenize (param $tp i32) (param $tl i32) (param $sp i32) (result i32)
    (local $i i32) (local $start i32) (local $cnt i32)
    (local.set $i (i32.const 0))
    (local.set $start (i32.const 0))
    (local.set $cnt (i32.const 0))
    (block $done
      (loop $lp
        (br_if $done (i32.ge_u (local.get $i) (local.get $tl)))
        (if (i32.eq (i32.load8_u (i32.add (local.get $tp) (local.get $i))) (i32.const 10))
          (then
            (i32.store (i32.add (local.get $sp) (i32.shl (local.get $cnt) (i32.const 2))) (local.get $start))
            (local.set $cnt (i32.add (local.get $cnt) (i32.const 1)))
            (local.set $start (i32.add (local.get $i) (i32.const 1)))))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $lp)))
    (if (i32.lt_u (local.get $start) (local.get $tl))
      (then
        (i32.store (i32.add (local.get $sp) (i32.shl (local.get $cnt) (i32.const 2))) (local.get $start))
        (local.set $cnt (i32.add (local.get $cnt) (i32.const 1)))))
    (i32.store (i32.add (local.get $sp) (i32.shl (local.get $cnt) (i32.const 2))) (local.get $tl))
    (local.get $cnt))

  ;; ---- output writers (patch region) ----
  (func $putC (param $c i32)
    (if (i32.ge_u (global.get $g_dst) (global.get $PATCH_END)) (then (global.set $g_fail (i32.const 1)) (return)))
    (i32.store8 (global.get $g_dst) (local.get $c))
    (global.set $g_dst (i32.add (global.get $g_dst) (i32.const 1))))
  (func $putStr (param $p i32) (param $len i32)
    (if (i32.gt_u (i32.add (global.get $g_dst) (local.get $len)) (global.get $PATCH_END)) (then (global.set $g_fail (i32.const 1)) (return)))
    (memory.copy (global.get $g_dst) (local.get $p) (local.get $len))
    (global.set $g_dst (i32.add (global.get $g_dst) (local.get $len))))
  (func $putU32 (param $v i32)
    (local $tmp i32) (local $nd i32) (local $d i32)
    (local.set $tmp (i32.const 11000000))
    (local.set $nd (i32.const 0))
    (if (i32.eqz (local.get $v))
      (then (call $putC (i32.const 48)) (return)))
    (block $dd (loop $dl
      (br_if $dd (i32.eqz (local.get $v)))
      (local.set $d (i32.rem_u (local.get $v) (i32.const 10)))
      (i32.store8 (i32.add (local.get $tmp) (local.get $nd)) (i32.add (local.get $d) (i32.const 48)))
      (local.set $nd (i32.add (local.get $nd) (i32.const 1)))
      (local.set $v (i32.div_u (local.get $v) (i32.const 10)))
      (br $dl)))
    (block $dc (loop $cl
      (br_if $dc (i32.eqz (local.get $nd)))
      (local.set $nd (i32.sub (local.get $nd) (i32.const 1)))
      (call $putC (i32.load8_u (i32.add (local.get $tmp) (local.get $nd))))
      (br $cl))))

  ;; push one (kind,count) run onto RUNS_FULL (10MB), merging with previous.
  (func $pushF (param $kind i32) (param $count i32)
    (local $at i32)
    (if (i32.le_s (local.get $count) (i32.const 0)) (then (return)))
    (if (i32.gt_s (global.get $g_rf) (i32.const 0))
      (then
        (local.set $at (i32.add (i32.const 10485760) (i32.mul (i32.sub (global.get $g_rf) (i32.const 1)) (i32.const 8))))
        (if (i32.eq (i32.load (local.get $at)) (local.get $kind))
          (then
            (i32.store (i32.add (local.get $at) (i32.const 4))
              (i32.add (i32.load (i32.add (local.get $at) (i32.const 4))) (local.get $count)))
            (return)))))
    (local.set $at (i32.add (i32.const 10485760) (i32.mul (global.get $g_rf) (i32.const 8))))
    (i32.store (local.get $at) (local.get $kind))
    (i32.store (i32.add (local.get $at) (i32.const 4)) (local.get $count))
    (global.set $g_rf (i32.add (global.get $g_rf) (i32.const 1))))

  ;; write one patch line: op byte, the line bytes, and \n%\n when it had no \n.
  ;; which: 0 = old text, 1 = new text. lineIdx: line number.
  (func $writeLine (param $op i32) (param $which i32) (param $lineIdx i32) (param $oldP i32) (param $newP i32)
    (local $sp i32) (local $tp i32) (local $s0 i32) (local $s1 i32) (local $len i32)
    (if (i32.eqz (local.get $which))
      (then (local.set $sp (i32.const 4194304)) (local.set $tp (local.get $oldP)))
      (else (local.set $sp (i32.const 4456448)) (local.set $tp (local.get $newP))))
    (local.set $s0 (i32.load (i32.add (local.get $sp) (i32.shl (local.get $lineIdx) (i32.const 2)))))
    (local.set $s1 (i32.load (i32.add (local.get $sp) (i32.shl (i32.add (local.get $lineIdx) (i32.const 1)) (i32.const 2)))))
    (local.set $len (i32.sub (local.get $s1) (local.get $s0)))
    (call $putC (local.get $op))
    (if (i32.gt_u (i32.add (global.get $g_dst) (local.get $len)) (global.get $PATCH_END)) (then (global.set $g_fail (i32.const 1)) (return)))
    (memory.copy (global.get $g_dst) (i32.add (local.get $tp) (local.get $s0)) (local.get $len))
    (global.set $g_dst (i32.add (global.get $g_dst) (local.get $len)))
    (if (i32.ne (i32.load8_u (i32.add (i32.add (local.get $tp) (local.get $s0)) (i32.sub (local.get $len) (i32.const 1)))) (i32.const 10))
      (then (call $putC (i32.const 10)) (call $putC (i32.const 37)) (call $putC (i32.const 10)))))

  ;; render the patch for one case; returns patch length or -1.
  (func $render (param $n i32) (param $m i32) (param $pre i32) (param $suf i32) (param $rc i32)
                 (param $oldP i32) (param $newP i32) (result i32)
    (local $i i32) (local $kind i32) (local $count i32)
    (local $o i32) (local $p i32) (local $deleted i32) (local $inserted i32)
    (local $cc i32) (local $at i32) (local $H i32)
    (local $ci i32) (local $hs i32) (local $he i32)
    (local $fo i32) (local $fp i32) (local $lo i32) (local $lp i32) (local $ld i32) (local $li i32)
    (local $oldStart i32) (local $newStart i32) (local $after i32) (local $oldEnd i32) (local $newEnd i32)
    (local $co i32) (local $cp i32) (local $cd i32) (local $ci2 i32) (local $j i32)
    (global.set $g_dst (global.get $PATCH))
    (global.set $g_fail (i32.const 0))
    (global.set $g_rf (i32.const 0))
    ;; full runs: (KEEP,pre) + mid runs + (KEEP,suf)
    (call $pushF (i32.const 0) (local.get $pre))
    (local.set $i (i32.const 0))
    (block $dm (loop $lm
      (br_if $dm (i32.ge_u (local.get $i) (local.get $rc)))
      (call $pushF
        (i32.load (i32.add (i32.const 9437184) (i32.mul (local.get $i) (i32.const 8))))
        (i32.load (i32.add (i32.add (i32.const 9437184) (i32.mul (local.get $i) (i32.const 8))) (i32.const 4))))
      (local.set $i (i32.add (local.get $i) (i32.const 1)))
      (br $lm)))
    (call $pushF (i32.const 0) (local.get $suf))
    ;; changes at 10616832: entries (o,p,dels,ins), 16 bytes each
    (local.set $o (i32.const 0)) (local.set $p (i32.const 0))
    (local.set $deleted (i32.const 0)) (local.set $inserted (i32.const 0))
    (local.set $cc (i32.const 0))
    (local.set $i (i32.const 0))
    (block $dr (loop $lr
      (br_if $dr (i32.ge_u (local.get $i) (global.get $g_rf)))
      (local.set $kind (i32.load (i32.add (i32.const 10485760) (i32.mul (local.get $i) (i32.const 8)))))
      (local.set $count (i32.load (i32.add (i32.add (i32.const 10485760) (i32.mul (local.get $i) (i32.const 8))) (i32.const 4))))
      (if (i32.eqz (local.get $kind))
        (then
          (local.set $o (i32.add (local.get $o) (local.get $count)))
          (local.set $p (i32.add (local.get $p) (local.get $count))))
        (else
          (local.set $at (i32.const 0))
          (if (i32.gt_s (local.get $cc) (i32.const 0))
            (then
              (local.set $at (i32.add (i32.const 10616832) (i32.mul (i32.sub (local.get $cc) (i32.const 1)) (i32.const 16))))
              (if (i32.and
                    (i32.eq (i32.add (i32.load (local.get $at)) (i32.load (i32.add (local.get $at) (i32.const 8)))) (local.get $o))
                    (i32.eq (i32.add (i32.load (i32.add (local.get $at) (i32.const 4))) (i32.load (i32.add (local.get $at) (i32.const 12)))) (local.get $p)))
                (then (local.set $at (i32.const 1)))
                (else (local.set $at (i32.const 0))))))
          (if (i32.eqz (local.get $at))
            (then
              (if (i32.ge_u (local.get $cc) (i32.const 16384)) (then (return (i32.const -1))))
              (local.set $at (i32.add (i32.const 10616832) (i32.mul (local.get $cc) (i32.const 16))))
              (i32.store (local.get $at) (local.get $o))
              (i32.store (i32.add (local.get $at) (i32.const 4)) (local.get $p))
              (i32.store (i32.add (local.get $at) (i32.const 8)) (i32.const 0))
              (i32.store (i32.add (local.get $at) (i32.const 12)) (i32.const 0))
              (local.set $cc (i32.add (local.get $cc) (i32.const 1)))))
          ;; $at now points at the current change (recompute to be safe)
          (local.set $at (i32.add (i32.const 10616832) (i32.mul (i32.sub (local.get $cc) (i32.const 1)) (i32.const 16))))
          (if (i32.eq (local.get $kind) (i32.const 1))
            (then
              (i32.store (i32.add (local.get $at) (i32.const 8)) (i32.add (i32.load (i32.add (local.get $at) (i32.const 8))) (local.get $count)))
              (local.set $o (i32.add (local.get $o) (local.get $count)))
              (local.set $deleted (i32.add (local.get $deleted) (local.get $count))))
            (else
              (i32.store (i32.add (local.get $at) (i32.const 12)) (i32.add (i32.load (i32.add (local.get $at) (i32.const 12))) (local.get $count)))
              (local.set $p (i32.add (local.get $p) (local.get $count)))
              (local.set $inserted (i32.add (local.get $inserted) (local.get $count)))))))
      (local.set $i (i32.add (local.get $i) (i32.const 1)))
      (br $lr)))
    ;; count hunks
    (local.set $H (i32.const 0))
    (local.set $ci (i32.const 0))
    (block $dh (loop $lh
      (br_if $dh (i32.ge_u (local.get $ci) (local.get $cc)))
      (if (i32.eqz (local.get $ci))
        (then (local.set $H (i32.add (local.get $H) (i32.const 1))))
        (else
          (local.set $at (i32.add (i32.const 10616832) (i32.mul (i32.sub (local.get $ci) (i32.const 1)) (i32.const 16))))
          (local.set $co (i32.load (i32.add (i32.const 10616832) (i32.mul (local.get $ci) (i32.const 16)))))
          (if (i32.gt_s (i32.sub (local.get $co) (i32.add (i32.load (local.get $at)) (i32.load (i32.add (local.get $at) (i32.const 8))))) (i32.const 6))
            (then (local.set $H (i32.add (local.get $H) (i32.const 1)))))))
      (local.set $ci (i32.add (local.get $ci) (i32.const 1)))
      (br $lh)))
    ;; header
    (call $putStr (i32.const 12000000) (i32.const 19))
    (call $putU32 (local.get $n))
    (call $putStr (i32.const 12000019) (i32.const 5))
    (call $putU32 (local.get $m))
    (call $putStr (i32.const 12000024) (i32.const 7))
    (call $putU32 (local.get $H))
    (call $putStr (i32.const 12000031) (i32.const 9))
    (call $putU32 (local.get $deleted))
    (call $putStr (i32.const 12000040) (i32.const 10))
    (call $putU32 (local.get $inserted))
    (call $putC (i32.const 10))
    ;; hunks
    (local.set $hs (i32.const 0))
    (local.set $ci (i32.const 0))
    (block $dhu (loop $lhu
      (br_if $dhu (i32.gt_u (local.get $ci) (local.get $cc)))
      (if (i32.or
            (i32.eq (local.get $ci) (local.get $cc))
            (i32.and (i32.gt_s (local.get $ci) (i32.const 0))
              (i32.gt_s
                (i32.sub
                  (i32.load (i32.add (i32.const 10616832) (i32.mul (local.get $ci) (i32.const 16))))
                  (i32.add
                    (i32.load (i32.add (i32.const 10616832) (i32.mul (i32.sub (local.get $ci) (i32.const 1)) (i32.const 16))))
                    (i32.load (i32.add (i32.add (i32.const 10616832) (i32.mul (i32.sub (local.get $ci) (i32.const 1)) (i32.const 16))) (i32.const 8)))))
                (i32.const 6))))
        (then
          (if (i32.gt_s (local.get $ci) (local.get $hs))
            (then
              (local.set $he (local.get $ci))
              (local.set $at (i32.add (i32.const 10616832) (i32.mul (local.get $hs) (i32.const 16))))
              (local.set $fo (i32.load (local.get $at)))
              (local.set $fp (i32.load (i32.add (local.get $at) (i32.const 4))))
              (local.set $at (i32.add (i32.const 10616832) (i32.mul (i32.sub (local.get $he) (i32.const 1)) (i32.const 16))))
              (local.set $lo (i32.load (local.get $at)))
              (local.set $lp (i32.load (i32.add (local.get $at) (i32.const 4))))
              (local.set $ld (i32.load (i32.add (local.get $at) (i32.const 8))))
              (local.set $li (i32.load (i32.add (local.get $at) (i32.const 12))))
              (local.set $oldStart (local.get $fo))
              (if (i32.gt_s (local.get $oldStart) (i32.const 3)) (then (local.set $oldStart (i32.sub (local.get $fo) (i32.const 3)))) (else (local.set $oldStart (i32.const 0))))
              (local.set $newStart (i32.sub (local.get $fp) (i32.sub (local.get $fo) (local.get $oldStart))))
              (local.set $after (i32.sub (local.get $n) (i32.add (local.get $lo) (local.get $ld))))
              (if (i32.gt_s (local.get $after) (i32.const 3)) (then (local.set $after (i32.const 3))))
              (local.set $oldEnd (i32.add (i32.add (local.get $lo) (local.get $ld)) (local.get $after)))
              (local.set $newEnd (i32.add (i32.add (local.get $lp) (local.get $li)) (local.get $after)))
              (call $putStr (i32.const 12000050) (i32.const 2))
              (call $putU32 (i32.add (local.get $oldStart) (i32.const 1)))
              (call $putC (i32.const 32))
              (call $putU32 (i32.sub (local.get $oldEnd) (local.get $oldStart)))
              (call $putC (i32.const 32))
              (call $putU32 (i32.add (local.get $newStart) (i32.const 1)))
              (call $putC (i32.const 32))
              (call $putU32 (i32.sub (local.get $newEnd) (local.get $newStart)))
              (call $putC (i32.const 10))
              (local.set $at (local.get $oldStart))
              (local.set $j (local.get $hs))
              (block $dhc (loop $lhc
                (br_if $dhc (i32.ge_u (local.get $j) (local.get $he)))
                (local.set $co (i32.load (i32.add (i32.const 10616832) (i32.mul (local.get $j) (i32.const 16)))))
                (local.set $cp (i32.load (i32.add (i32.add (i32.const 10616832) (i32.mul (local.get $j) (i32.const 16))) (i32.const 4))))
                (local.set $cd (i32.load (i32.add (i32.add (i32.const 10616832) (i32.mul (local.get $j) (i32.const 16))) (i32.const 8))))
                (local.set $ci2 (i32.load (i32.add (i32.add (i32.const 10616832) (i32.mul (local.get $j) (i32.const 16))) (i32.const 12))))
                (block $dke (loop $lke
                  (br_if $dke (i32.ge_u (local.get $at) (local.get $co)))
                  (call $writeLine (i32.const 61) (i32.const 0) (local.get $at) (local.get $oldP) (local.get $newP))
                  (local.set $at (i32.add (local.get $at) (i32.const 1)))
                  (br $lke)))
                (local.set $i (i32.const 0))
                (block $ddel (loop $ldel
                  (br_if $ddel (i32.ge_u (local.get $i) (local.get $cd)))
                  (call $writeLine (i32.const 45) (i32.const 0) (i32.add (local.get $co) (local.get $i)) (local.get $oldP) (local.get $newP))
                  (local.set $i (i32.add (local.get $i) (i32.const 1)))
                  (br $ldel)))
                (local.set $i (i32.const 0))
                (block $dins (loop $lins
                  (br_if $dins (i32.ge_u (local.get $i) (local.get $ci2)))
                  (call $writeLine (i32.const 43) (i32.const 1) (i32.add (local.get $cp) (local.get $i)) (local.get $oldP) (local.get $newP))
                  (local.set $i (i32.add (local.get $i) (i32.const 1)))
                  (br $lins)))
                (local.set $at (i32.add (local.get $co) (local.get $cd)))
                (local.set $j (i32.add (local.get $j) (i32.const 1)))
                (br $lhc)))
              (block $dke2 (loop $lke2
                (br_if $dke2 (i32.ge_u (local.get $at) (local.get $oldEnd)))
                (call $writeLine (i32.const 61) (i32.const 0) (local.get $at) (local.get $oldP) (local.get $newP))
                (local.set $at (i32.add (local.get $at) (i32.const 1)))
                (br $lke2)))))
          (local.set $hs (local.get $ci))))
      (local.set $ci (i32.add (local.get $ci) (i32.const 1)))
      (br $lhu)))
    (if (global.get $g_fail) (then (return (i32.const -1))))
    (i32.sub (global.get $g_dst) (global.get $PATCH)))

  ;; ---- one case end to end ----
  (func (export "run_case") (param $oldP i32) (param $oldL i32) (param $newP i32) (param $newL i32) (result i32)
    (local $n i32) (local $m i32) (local $i i32)
    (local $s0 i32) (local $s1 i32) (local $id i32)
    (local $pre i32) (local $suf i32) (local $N i32) (local $M i32) (local $rc i32)
    (if (i32.gt_u (i32.add (local.get $oldL) (local.get $newL)) (i32.const 3000000)) (then (return (i32.const -1))))
    (memory.fill (global.get $HT_BASE) (i32.const 0) (i32.const 4194304))
    (global.set $g_nextId (i32.const 0))
    (local.set $n (call $tokenize (local.get $oldP) (local.get $oldL) (i32.const 4194304)))
    (local.set $m (call $tokenize (local.get $newP) (local.get $newL) (i32.const 4456448)))
    (if (i32.or (i32.gt_u (local.get $n) (i32.const 65536)) (i32.gt_u (local.get $m) (i32.const 65536))) (then (return (i32.const -1))))
    (if (i32.gt_u (i32.add (local.get $n) (local.get $m)) (i32.const 131072)) (then (return (i32.const -1))))
    (local.set $i (i32.const 0))
    (block $d1 (loop $l1
      (br_if $d1 (i32.ge_u (local.get $i) (local.get $n)))
      (local.set $s0 (i32.load (i32.add (i32.const 4194304) (i32.shl (local.get $i) (i32.const 2)))))
      (local.set $s1 (i32.load (i32.add (i32.const 4194304) (i32.shl (i32.add (local.get $i) (i32.const 1)) (i32.const 2)))))
      (local.set $id (call $intern (i32.add (local.get $oldP) (local.get $s0)) (i32.sub (local.get $s1) (local.get $s0))
        (call $hash (i32.add (local.get $oldP) (local.get $s0)) (i32.sub (local.get $s1) (local.get $s0)))))
      (i32.store (i32.add (i32.const 4718592) (i32.shl (local.get $i) (i32.const 2))) (local.get $id))
      (local.set $i (i32.add (local.get $i) (i32.const 1)))
      (br $l1)))
    (local.set $i (i32.const 0))
    (block $d2 (loop $l2
      (br_if $d2 (i32.ge_u (local.get $i) (local.get $m)))
      (local.set $s0 (i32.load (i32.add (i32.const 4456448) (i32.shl (local.get $i) (i32.const 2)))))
      (local.set $s1 (i32.load (i32.add (i32.const 4456448) (i32.shl (i32.add (local.get $i) (i32.const 1)) (i32.const 2)))))
      (local.set $id (call $intern (i32.add (local.get $newP) (local.get $s0)) (i32.sub (local.get $s1) (local.get $s0))
        (call $hash (i32.add (local.get $newP) (local.get $s0)) (i32.sub (local.get $s1) (local.get $s0)))))
      (i32.store (i32.add (i32.const 4980736) (i32.shl (local.get $i) (i32.const 2))) (local.get $id))
      (local.set $i (i32.add (local.get $i) (i32.const 1)))
      (br $l2)))
    (local.set $pre (i32.const 0))
    (block $dp (loop $lp
      (br_if $dp (i32.ge_u (local.get $pre) (local.get $n)))
      (br_if $dp (i32.ge_u (local.get $pre) (local.get $m)))
      (br_if $dp (i32.ne
        (i32.load (i32.add (i32.const 4718592) (i32.shl (local.get $pre) (i32.const 2))))
        (i32.load (i32.add (i32.const 4980736) (i32.shl (local.get $pre) (i32.const 2))))))
      (local.set $pre (i32.add (local.get $pre) (i32.const 1)))
      (br $lp)))
    (local.set $suf (i32.const 0))
    (block $ds (loop $ls
      (br_if $ds (i32.ge_u (local.get $suf) (i32.sub (local.get $n) (local.get $pre))))
      (br_if $ds (i32.ge_u (local.get $suf) (i32.sub (local.get $m) (local.get $pre))))
      (br_if $ds (i32.ne
        (i32.load (i32.add (i32.const 4718592) (i32.shl (i32.sub (i32.sub (local.get $n) (i32.const 1)) (local.get $suf)) (i32.const 2))))
        (i32.load (i32.add (i32.const 4980736) (i32.shl (i32.sub (i32.sub (local.get $m) (i32.const 1)) (local.get $suf)) (i32.const 2))))))
      (local.set $suf (i32.add (local.get $suf) (i32.const 1)))
      (br $ls)))
    (local.set $N (i32.sub (i32.sub (local.get $n) (local.get $pre)) (local.get $suf)))
    (local.set $M (i32.sub (i32.sub (local.get $m) (local.get $pre)) (local.get $suf)))
    (local.set $rc (call $myers (local.get $N) (local.get $M)
      (i32.add (i32.const 4718592) (i32.shl (local.get $pre) (i32.const 2)))
      (i32.add (i32.const 4980736) (i32.shl (local.get $pre) (i32.const 2)))
      (i32.const 9437184)))
    (if (i32.lt_s (local.get $rc) (i32.const 0)) (then (return (i32.const -1))))
    (call $render (local.get $n) (local.get $m) (local.get $pre) (local.get $suf) (local.get $rc)
      (local.get $oldP) (local.get $newP)))

  ;; header literals
  (data (i32.const 12000000) "makefun-diff/1 old=")
  (data (i32.const 12000019) " new=")
  (data (i32.const 12000024) " hunks=")
  (data (i32.const 12000031) " deleted=")
  (data (i32.const 12000040) " inserted=")
  (data (i32.const 12000050) "@ ")
)

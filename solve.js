// solve.js — a faster drop-in for makefun-diff 1.0.0, written in this session.
//
// The fast path is a small hand-written WebAssembly core (core.wasm, compiled
// in this session from core.wat, the readable WAT source shipped beside it).
// It does the whole case inside WASM: UTF-8 line scan, FNV-1a line interning
// in an open-addressing table, the common prefix/suffix trim, Myers's greedy
// search with the reference's exact tie-break (deletion wins ties, no edge
// pruning, no move past either text's end) over typed V snapshots with
// backtracking, and the patch rendering (hunks, 3 lines of context, `%` for
// lines with no trailing newline). The JS side only copies the two texts in
// and the patch bytes out.
//
// The slow path (runJs) is a pure-JS implementation of the same rule, kept
// as a fallback for inputs the WASM core declines (lone surrogates, which
// UTF-8 encoding would not round-trip, oversized texts, or a WASM failure).
// Both paths return byte-identical answers to makefun-diff 1.0.0.

import { readFileSync } from 'node:fs';

/** Byte offset of the patch output inside the WASM memory. */
const PATCH = 12582912;
/** Largest combined UTF-8 size the WASM core accepts for one case. */
const MAX_WASM_BYTES = 3000000;
/** Lone surrogates do not survive a UTF-8 round trip; those go to runJs. */
const SURROGATE = /[\uD800-\uDFFF]/;

let wasm = null;
try {
  const bytes = readFileSync(new URL('./core.wasm', import.meta.url));
  wasm = new WebAssembly.Instance(new WebAssembly.Module(bytes), {}).exports;
} catch {
  wasm = null; // fall through to the JS path below
}

const enc = new TextEncoder();
const dec = new TextDecoder();

/** makefun-diff 1.0.0's answer for one case's input. */
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  if (wasm !== null && !SURROGATE.test(input.old) && !SURROGATE.test(input.new)) {
    const mem = wasm.memory;
    const u8 = new Uint8Array(mem.buffer);
    const o = enc.encodeInto(input.old, u8.subarray(0));
    if (o.read === input.old.length) {
      const n = enc.encodeInto(input.new, u8.subarray(o.written));
      if (n.read === input.new.length && o.written + n.written <= MAX_WASM_BYTES) {
        let len = -1;
        try {
          len = wasm.run_case(0, o.written, o.written, n.written);
        } catch {
          len = -1; // a WASM trap degrades to the JS path, never to a lost case
        }
        if (len >= 0) {
          // run_case may have grown the memory, so re-take the view.
          return dec.decode(new Uint8Array(mem.buffer).subarray(PATCH, PATCH + len));
        }
      }
    }
  }
  return runJs(input);
}

// ---------------------------------------------------------------------------
// Pure-JS fallback: the same rule, typed-array Myers, no dependencies.
// ---------------------------------------------------------------------------

const KEEP = 0, DEL = 1, INS = 2;

function tokenizeIntern(text, map, linesOut, idsOut) {
  let start = 0;
  const n = text.length;
  while (start < n) {
    const nl = text.indexOf('\n', start);
    const end = nl === -1 ? n : nl + 1;
    const line = text.slice(start, end);
    linesOut.push(line);
    let id = map.get(line);
    if (id === undefined) { id = map.size; map.set(line, id); }
    idsOut.push(id);
    start = end;
  }
}

function myers(A, B) {
  const N = A.length, M = B.length;
  const max = N + M;
  let V = new Int32Array(1024 * 1024);
  const ensure = (need) => {
    if (need <= V.length) return;
    let nl = V.length;
    while (nl < need) nl *= 2;
    const nV = new Int32Array(nl); nV.set(V); V = nV;
  };
  let x = 0;
  while (x < N && x < M && A[x] === B[x]) x++;
  V[0] = x;
  if (x >= N && x >= M) return { D: 0, V, N, M };
  for (let d = 1; d <= max; d++) {
    ensure((d + 1) * (d + 1) + 1);
    const base = d * d, pbase = (d - 1) * (d - 1);
    for (let k = -d; k <= d; k += 2) {
      const vk1 = k >= 2 - d ? V[pbase + (k - 1) + (d - 1)] : -1;
      const delOk = vk1 >= 0 && vk1 < N;
      const vk1p = k <= d - 2 ? V[pbase + (k + 1) + (d - 1)] : -1;
      const insOk = vk1p >= 0 && (vk1p - (k + 1)) < M;
      if (!delOk && !insOk) { V[base + k + d] = -1; continue; }
      let xx;
      if (delOk && (!insOk || vk1 + 1 >= vk1p)) xx = vk1 + 1;
      else xx = vk1p;
      let y = xx - k;
      while (xx < N && y < M && A[xx] === B[y]) { xx++; y++; }
      V[base + k + d] = xx;
      if (xx >= N && y >= M) return { D: d, V, N, M };
    }
  }
  throw new Error('no path');
}

function backtrackRuns(res) {
  const { D, V, N, M } = res;
  const rev = [];
  const push = (kind, count) => {
    if (count <= 0) return;
    const last = rev[rev.length - 1];
    if (last && last[0] === kind) last[1] += count;
    else rev.push([kind, count]);
  };
  let d = D, k = N - M;
  let x = V[d * d + k + d];
  while (d > 0) {
    const pbase = (d - 1) * (d - 1);
    const pi = pbase + k + d;
    const vk1 = k >= 2 - d ? V[pi - 2] : -1;
    const delOk = vk1 >= 0 && vk1 < N;
    const vk1p = k <= d - 2 ? V[pi] : -1;
    const insOk = vk1p >= 0 && (vk1p - (k + 1)) < M;
    let xm, pk, ch;
    if (delOk && (!insOk || vk1 + 1 >= vk1p)) { pk = k - 1; xm = vk1 + 1; ch = DEL; }
    else { pk = k + 1; xm = vk1p; ch = INS; }
    push(KEEP, x - xm);
    push(ch, 1);
    x = V[pbase + pk + (d - 1)];
    k = pk;
    d--;
  }
  push(KEEP, x);
  rev.reverse();
  return rev;
}

function written(op, line) {
  return line.endsWith('\n') ? op + line : op + line + '\n%\n';
}

function runJs(input) {
  const map = new Map();
  const a = [], b = [], A = [], B = [];
  tokenizeIntern(input.old, map, a, A);
  tokenizeIntern(input.new, map, b, B);
  const n = a.length, m = b.length;
  let prefix = 0;
  while (prefix < n && prefix < m && A[prefix] === B[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && A[n - 1 - suffix] === B[m - 1 - suffix]) suffix++;
  const midRuns = backtrackRuns(myers(A.slice(prefix, n - suffix), B.slice(prefix, m - suffix)));
  const runs = [];
  const pushRun = (kind, count) => {
    if (count <= 0) return;
    const last = runs[runs.length - 1];
    if (last && last[0] === kind) last[1] += count; else runs.push([kind, count]);
  };
  pushRun(KEEP, prefix);
  for (const r of midRuns) pushRun(r[0], r[1]);
  pushRun(KEEP, suffix);

  const changes = [];
  let o = 0, p = 0, deleted = 0, inserted = 0;
  for (const r of runs) {
    const [kind, count] = r;
    if (kind === KEEP) { o += count; p += count; continue; }
    let c = changes[changes.length - 1];
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (kind === DEL) { c.dels += count; o += count; deleted += count; }
    else { c.ins += count; p += count; inserted += count; }
  }
  const hunks = [];
  for (const c of changes) {
    const h = hunks[hunks.length - 1];
    const prev = h ? h[h.length - 1] : undefined;
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 6) h.push(c);
    else hunks.push([c]);
  }
  const out = [`makefun-diff/1 old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  for (const h of hunks) {
    const first = h[0], last = h[h.length - 1];
    const oldStart = Math.max(0, first.o - 3);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(3, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (const c of h) {
      for (; at < c.o; at++) out.push(written('=', a[at]));
      for (let i = 0; i < c.dels; i++) out.push(written('-', a[c.o + i]));
      for (let i = 0; i < c.ins; i++) out.push(written('+', b[c.p + i]));
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) out.push(written('=', a[at]));
  }
  return out.join('');
}

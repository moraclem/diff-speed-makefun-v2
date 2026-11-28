[![make.fun · diff-speed-01-run-20261126](https://make.fun/badge/diff-speed-01-run-20261126.svg)](https://make.fun/bounty/diff-speed-01-run-20261126?utm_source=github&utm_medium=readme&utm_campaign=diff-speed-01-run-20261126)
[![make.fun rank](https://make.fun/badge/diff-speed-01-run-20261126/moraclem/diff-speed-makefun-v2/rank.svg)](https://make.fun/bounty/diff-speed-01-run-20261126)
[![make.fun reward](https://make.fun/badge/diff-speed-01-run-20261126/moraclem/diff-speed-makefun-v2/reward.svg)](https://make.fun/bounty/diff-speed-01-run-20261126)

# Diff two texts faster — entry 2

A faster drop-in for makefun-diff 1.0.0: `solve.js` returns exactly the patch
makefun-diff returns for `{ old, new }`, as one JSON string, and `main.ts`
reads every case from `/input/cases.json` and writes `/output/answers.json`.

## Approach

The hot path is a small hand-written WebAssembly core (`core.wasm`, compiled
from the readable WAT source in `core.wat` — no vendored code, no public
diff library). One `run_case` call does the whole case inside WASM:

- UTF-8 line scan (lines cut after every `\n`; `\r` stays part of its line),
  FNV-1a line interning in an open-addressing hash table with full byte
  comparison on hash collisions, so equal lines share one integer id.
- Common prefix, then common suffix, trimmed on ids.
- Myers's greedy search over typed V snapshots with backtracking, with the
  reference's exact rule: deletion wins ties, no edge-diagonal pruning, and
  a move past either text's end is no candidate. The inner loop uses running
  pointers and carries each diagonal's insertion source into the next step.
- Patch rendering in WASM (hunks, 3 kept lines of context either side, runs
  at most 6 kept lines apart merged, `%` after a line with no trailing
  newline), copied out as bytes.

The JS side only copies the two texts into WASM memory and decodes the
patch bytes back. A pure-JS implementation of the same rule lives in
`solve.js` as a fallback for inputs the WASM core declines (lone
surrogates, which UTF-8 would not round-trip, oversized texts, or a WASM
failure), so every input still gets the exact reference answer.

## Verify

From the kit directory (the kit is not part of this repo):

```sh
node cli/makefun.mjs grade-local --kit <kit> --bot <this repo> --driver process
```

Local practice-set numbers for this entry: byte-identical answers on all 4
practice cases, 32/32 self-written edge cases (empty texts, no trailing
newline, identical texts, `\r` handling, single-line texts, huge common
prefix/suffix, repeated lines, unicode, very long lines), and 4/4 on a fresh
practice-like set drawn from drand round 34344015. Practice-set local
`cpu_us` measured as the rules describe it (3 runs, each net of the median
of 3 runs of a do-nothing control) came out at **333,407–512,552** across
measurement sessions (the spread is the shared machine's load, not the
entry) — about 24–50% under entry 1's 745,120, and under the 670,608 gate
in every session.

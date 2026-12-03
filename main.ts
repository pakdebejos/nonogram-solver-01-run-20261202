// B: line propagation + full probing at every node + DFS on most-constrained cell.
// Nonogram solver — variant B.
// Node 22 runs `node /bot/main.ts`: plain JavaScript (erasable-syntax safe), Node built-ins only.
// One run answers all 10 instances in /input, writing /output/<id>/solution.txt.
// Deterministic: no clock, no randomness, no environment reads except the input/output dirs.
// Work is budgeted by counting line solves, never by wall time.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// Per-puzzle work budget, counted in line solves (deterministic, never wall-clock).
const WORK_LIMIT = 200000;
// DFS nesting guard (a safety valve; propagation normally keeps depth small).
const DEPTH_LIMIT = 800;
// Per-probe work cap for variant B: set to WORK_LIMIT, i.e. a probe may use the
// whole per-puzzle budget — measured probes that crack a puzzle need up to
// ~190k work, while a probe on a resistant grid stops on its own after 20-50k
// (a pass that fixes nothing ends it), so the cap binds only on productive probes.
const PROBE_WORK_CAP = 200000;

function readPuzzle(text) {
  const lines = text.trim().split('\n');
  const [W, H] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  return { W, H, rows: lines.slice(1, 1 + H).map(clue), cols: lines.slice(1 + H, 1 + H + W).map(clue) };
}

// ---- Exact line solver: DP over block placements (forward/backward reachability). ----
// solve(line, clue, out): writes into `out` every cell all placements agree on
// (UNKNOWN where placements disagree); returns false when no placement fits.
class LineSolver {
  constructor(Lmax, Kmax) {
    this.fwd = new Uint8Array((Kmax + 1) * (Lmax + 1));
    this.bwd = new Uint8Array((Kmax + 1) * (Lmax + 2));
    this.emptyBefore = new Int32Array(Lmax + 1);
    this.filledBefore = new Int32Array(Lmax + 1);
    this.canEmpty = new Uint8Array(Lmax);
    this.fillMark = new Int32Array(Lmax + 1);
  }
  solve(line, clue, out) {
    const L = line.length;
    const k = clue.length;
    const fwd = this.fwd, bwd = this.bwd;
    const emptyBefore = this.emptyBefore, filledBefore = this.filledBefore;
    const canEmpty = this.canEmpty, fillMark = this.fillMark;
    fwd.fill(0);
    bwd.fill(0);
    const W1 = L + 1, W2 = L + 2;
    for (let i = 0; i < L; i++) {
      emptyBefore[i + 1] = emptyBefore[i] + (line[i] === EMPTY ? 1 : 0);
      filledBefore[i + 1] = filledBefore[i] + (line[i] === FILLED ? 1 : 0);
    }
    const noEmpty = (a, b) => emptyBefore[b] - emptyBefore[a] === 0;
    const noFilled = (a, b) => filledBefore[b] - filledBefore[a] === 0;
    for (let i = 0; i <= L; i++) fwd[i] = noFilled(0, i) ? 1 : 0;
    for (let j = 1; j <= k; j++) {
      const len = clue[j - 1];
      const base = j * W1, prev = (j - 1) * W1;
      for (let i = 1; i <= L; i++) {
        let ok = fwd[base + i - 1] === 1 && line[i - 1] !== FILLED;
        const s = i - len;
        if (!ok && s >= 0 && noEmpty(s, i)) {
          if (j === 1) ok = fwd[s] === 1;
          else ok = s >= 1 && line[s - 1] !== FILLED && fwd[prev + s - 1] === 1;
        }
        fwd[base + i] = ok ? 1 : 0;
      }
    }
    if (fwd[k * W1 + L] !== 1) return false;
    for (let i = 0; i <= L; i++) bwd[k * W2 + i] = noFilled(i, L) ? 1 : 0;
    for (let j = k - 1; j >= 0; j--) {
      const len = clue[j];
      const base = j * W2, next = (j + 1) * W2;
      for (let i = L - 1; i >= 0; i--) {
        let ok = line[i] !== FILLED && bwd[base + i + 1] === 1;
        const e = i + len;
        if (!ok && e <= L && noEmpty(i, e)) {
          if (j === k - 1) ok = bwd[k * W2 + e] === 1;
          else ok = e < L && line[e] !== FILLED && bwd[next + e + 1] === 1;
        }
        bwd[base + i] = ok ? 1 : 0;
      }
    }
    for (let c = 0; c < L; c++) {
      if (line[c] === FILLED) { canEmpty[c] = 0; continue; }
      let ce = 0;
      for (let j = 0; j <= k; j++) {
        if (fwd[j * W1 + c] === 1 && bwd[j * W2 + c + 1] === 1) { ce = 1; break; }
      }
      canEmpty[c] = ce;
    }
    for (let i = 0; i <= L; i++) fillMark[i] = 0;
    for (let j = 0; j < k; j++) {
      const len = clue[j];
      for (let s = 0; s + len <= L; s++) {
        if (!noEmpty(s, s + len)) continue;
        const left = j === 0 ? fwd[s] === 1 : s >= 1 && line[s - 1] !== FILLED && fwd[j * W1 + s - 1] === 1;
        if (!left) continue;
        const e = s + len;
        const right = j === k - 1 ? bwd[k * W2 + e] === 1 : e < L && line[e] !== FILLED && bwd[(j + 1) * W2 + e + 1] === 1;
        if (!right) continue;
        fillMark[s]++;
        fillMark[e]--;
      }
    }
    let run = 0;
    for (let c = 0; c < L; c++) {
      run += fillMark[c];
      const f = run > 0;
      const e = canEmpty[c] === 1;
      if (!f && !e) return false;
      out[c] = f && e ? UNKNOWN : f ? FILLED : EMPTY;
    }
    return true;
  }
}

// ---- Propagation to a fixed point over rows/columns, with dirty-line tracking. ----
class Propagator {
  constructor(puzzle) {
    this.p = puzzle;
    const { W, H, rows, cols } = puzzle;
    let Kmax = 1;
    for (const r of rows) if (r.length > Kmax) Kmax = r.length;
    for (const c of cols) if (c.length > Kmax) Kmax = c.length;
    this.ls = new LineSolver(Math.max(W, H), Kmax);
    this.rowBuf = new Int8Array(W);
    this.rowOut = new Int8Array(W);
    this.colBuf = new Int8Array(H);
    this.colOut = new Int8Array(H);
    this.work = 0; // line solves spent on this puzzle (the work budget's unit)
    this.overBudget = false;
  }
  // Mutates grid in place. Returns 'solved' | 'stuck' | 'contradiction'.
  // budget is an absolute cap on this.work; exceeding it returns 'stuck'.
  solve(grid, budget, dirtyRows, dirtyCols) {
    const { W, H, rows, cols } = this.p;
    const rowDirty = dirtyRows ?? new Uint8Array(H).fill(1);
    const colDirty = dirtyCols ?? new Uint8Array(W).fill(1);
    const { ls, rowBuf, rowOut, colBuf, colOut } = this;
    for (let more = true; more;) {
      more = false;
      for (let y = 0; y < H; y++) {
        if (!rowDirty[y]) continue;
        rowDirty[y] = 0;
        let unknown = 0;
        for (let x = 0; x < W; x++) {
          rowBuf[x] = grid[y * W + x];
          if (rowBuf[x] === UNKNOWN) unknown++;
        }
        if (unknown === 0) continue;
        if (++this.work > budget) { this.overBudget = true; return 'stuck'; }
        if (!ls.solve(rowBuf, rows[y], rowOut)) return 'contradiction';
        for (let x = 0; x < W; x++) {
          if (rowOut[x] !== rowBuf[x]) {
            grid[y * W + x] = rowOut[x];
            colDirty[x] = 1;
            more = true;
          }
        }
      }
      for (let x = 0; x < W; x++) {
        if (!colDirty[x]) continue;
        colDirty[x] = 0;
        let unknown = 0;
        for (let y = 0; y < H; y++) {
          colBuf[y] = grid[y * W + x];
          if (colBuf[y] === UNKNOWN) unknown++;
        }
        if (unknown === 0) continue;
        if (++this.work > budget) { this.overBudget = true; return 'stuck'; }
        if (!ls.solve(colBuf, cols[x], colOut)) return 'contradiction';
        for (let y = 0; y < H; y++) {
          if (colOut[y] !== colBuf[y]) {
            grid[y * W + x] = colOut[y];
            rowDirty[y] = 1;
            more = true;
          }
        }
      }
    }
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return 'stuck';
    return this.verify(grid) ? 'solved' : 'contradiction';
  }
  verify(grid) {
    const { W, H, rows, cols } = this.p;
    const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
    for (let y = 0; y < H; y++) {
      const got = [];
      let run = 0;
      for (let x = 0; x < W; x++) {
        if (grid[y * W + x] === FILLED) run++;
        else if (run > 0) { got.push(run); run = 0; }
      }
      if (run > 0) got.push(run);
      if (!same(got, rows[y])) return false;
    }
    for (let x = 0; x < W; x++) {
      const got = [];
      let run = 0;
      for (let y = 0; y < H; y++) {
        if (grid[y * W + x] === FILLED) run++;
        else if (run > 0) { got.push(run); run = 0; }
      }
      if (run > 0) got.push(run);
      if (!same(got, cols[x])) return false;
    }
    return true;
  }
  // First unknown cell of the row/column with the fewest unknown cells.
  branchCell(grid) {
    const { W, H } = this.p;
    let best = -1, bestCount = Infinity;
    for (let y = 0; y < H; y++) {
      let n = 0, first = -1;
      for (let x = 0; x < W; x++) if (grid[y * W + x] === UNKNOWN) { n++; if (first < 0) first = y * W + x; }
      if (n > 0 && n < bestCount) { bestCount = n; best = first; }
    }
    for (let x = 0; x < W; x++) {
      let n = 0, first = -1;
      for (let y = 0; y < H; y++) if (grid[y * W + x] === UNKNOWN) { n++; if (first < 0) first = y * W + x; }
      if (n > 0 && n < bestCount) { bestCount = n; best = first; }
    }
    return best;
  }
}

// ---- Variant B: line propagation + FULL probing + DFS on the most-constrained cell. ----
// Probing: every unknown cell is tried both ways with propagation; a value that
// contradicts is ruled out (the other trial's deductions are adopted wholesale),
// and cells both trials agree on are fixed. Passes repeat until nothing moves.
// Probing runs at the root only: that is where it pays (a full probe cracks
// the near-unique puzzles to a handful of unknowns), while a probe on a
// probe-resistant grid costs tens of thousands of work units and fixes almost
// nothing, so deeper nodes use plain propagation. One probe call is capped at
// PROBE_WORK_CAP work (a capped probe keeps the fixes it already made).
function solvePuzzle(puzzle) {
  const prop = new Propagator(puzzle);
  const { W, H } = puzzle;
  let solution = null;
  let aborted = false;

  const trial = (grid, cell, value, cap) => {
    const g = grid.slice();
    g[cell] = value;
    const dr = new Uint8Array(H);
    const dc = new Uint8Array(W);
    dr[(cell / W) | 0] = 1;
    dc[cell % W] = 1;
    const status = prop.solve(g, cap, dr, dc);
    return { grid: g, status };
  };

  const probe = (grid, dr, dc) => {
    const cap = Math.min(WORK_LIMIT, prop.work + PROBE_WORK_CAP);
    let status = prop.solve(grid, cap, dr, dc);
    if (status !== 'stuck') return status;
    if (prop.overBudget) return 'stuck';
    for (let moved = true; moved;) {
      moved = false;
      for (let cell = 0; cell < grid.length; cell++) {
        if (solution) return 'stuck';
        if (grid[cell] !== UNKNOWN) continue;
        const a = trial(grid, cell, FILLED, cap);
        if (prop.overBudget) return 'stuck';
        if (a.status === 'solved') { grid.set(a.grid); return 'solved'; }
        const b = trial(grid, cell, EMPTY, cap);
        if (prop.overBudget) return 'stuck';
        if (b.status === 'solved' && a.status === 'contradiction') { grid.set(b.grid); return 'solved'; }
        if (a.status === 'contradiction' && b.status === 'contradiction') return 'contradiction';
        let changed = false;
        if (a.status === 'contradiction') { grid.set(b.grid); changed = true; }
        else if (b.status === 'contradiction') { grid.set(a.grid); changed = true; }
        else {
          for (let i = 0; i < grid.length; i++) {
            if (grid[i] === UNKNOWN && a.grid[i] !== UNKNOWN && a.grid[i] === b.grid[i]) {
              grid[i] = a.grid[i];
              changed = true;
            }
          }
          if (changed) {
            status = prop.solve(grid, cap);
            if (prop.overBudget) return 'stuck';
            if (status !== 'stuck') return status;
          }
        }
        if (changed) moved = true;
      }
    }
    return 'stuck';
  };

  const dfs = (grid, depth, dr, dc) => {
    if (solution || aborted) return;
    if (depth > DEPTH_LIMIT) { aborted = true; return; }
    // Probe at the root only; deeper nodes propagate plainly.
    const status = depth === 0 ? probe(grid, dr, dc) : prop.solve(grid, WORK_LIMIT, dr, dc);
    if (status === 'solved') { solution = grid; return; }
    // A probe stopped by its own cap (not the global limit) is not an abort:
    // the partial fixes stand and the search continues from them.
    if (prop.overBudget) {
      if (prop.work >= WORK_LIMIT) { aborted = true; return; }
      prop.overBudget = false;
    }
    if (status === 'contradiction') return;
    const cell = prop.branchCell(grid);
    if (cell < 0) return;
    for (const v of [FILLED, EMPTY]) {
      const g = grid.slice();
      g[cell] = v;
      const dr2 = new Uint8Array(H);
      const dc2 = new Uint8Array(W);
      dr2[(cell / W) | 0] = 1;
      dc2[cell % W] = 1;
      dfs(g, depth + 1, dr2, dc2);
      if (solution || aborted) return;
    }
  };
  const grid = new Int8Array(W * H);
  dfs(grid, 0, null, null);
  const out = solution ?? grid;
  if (!solution) prop.solve(out, WORK_LIMIT);
  LAST_STATS = { work: prop.work, solved: !!solution, aborted };
  return out;
}


// Per-puzzle stats of the last solve (deterministic; printed to stderr only).
let LAST_STATS = null;

// ---- Driver: one run answers every instance in /input. ----
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const puzzle = readPuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const grid = solvePuzzle(puzzle);
  if (LAST_STATS) console.error(id + ' work=' + LAST_STATS.work + ' solved=' + LAST_STATS.solved + ' aborted=' + LAST_STATS.aborted);
  const lines = [];
  for (let y = 0; y < puzzle.H; y++) {
    let s = '';
    for (let x = 0; x < puzzle.W; x++) s += grid[y * puzzle.W + x] === FILLED ? '#' : '.';
    lines.push(s);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), lines.join('\n') + '\n');
}

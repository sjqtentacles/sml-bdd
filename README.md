# sml-bdd

[![CI](https://github.com/sjqtentacles/sml-bdd/actions/workflows/ci.yml/badge.svg)](https://github.com/sjqtentacles/sml-bdd/actions/workflows/ci.yml)

**Reduced Ordered Binary Decision Diagrams** (ROBDDs) in pure Standard ML, with
a **hash-consing manager** so the representation is canonical.

A `manager` owns a unique table: every structurally distinct `(variable, low,
high)` triple is interned to one integer node id, and redundant nodes
(`low = high`) are never created. As a result two BDDs denote the same Boolean
function **iff they are the same node id** — so `equal` is id equality,
`bddTrue` is the `1` node, and `bddFalse` is the `0` node.

Variables are `1..n` (fixed at manager creation) and ordered by index. A node
`(v, lo, hi)` branches to `lo` when `v` is false and `hi` when `v` is true.

The manager is internally mutable (the table grows as nodes are built) but the
interface is deterministic — no FFI, threads, clock or randomness. The same
calls produce the same node ids under **MLton** and **Poly/ML**.

## API

```sml
structure Bdd : sig
  type bdd = int
  type manager
  type assignment = (int * bool) list
  exception Var of int

  val manager   : int -> manager           (* variables 1..n *)
  val numVars   : manager -> int
  val bddTrue   : bdd
  val bddFalse  : bdd
  val mkVar     : manager -> int -> bdd

  val bddNot    : manager -> bdd -> bdd
  val bddAnd    : manager -> bdd -> bdd -> bdd
  val bddOr     : manager -> bdd -> bdd -> bdd
  val bddXor    : manager -> bdd -> bdd -> bdd
  val bddImp    : manager -> bdd -> bdd -> bdd
  val bddIff    : manager -> bdd -> bdd -> bdd
  val ite       : manager -> bdd -> bdd -> bdd -> bdd

  val restrict  : manager -> bdd -> int -> bool -> bdd
  val exists    : manager -> bdd -> int -> bdd
  val forall    : manager -> bdd -> int -> bdd

  val satCount    : manager -> bdd -> int     (* over all numVars variables *)
  val satCountInf : manager -> bdd -> IntInf.int  (* same, never overflows *)
  val anySat    : manager -> bdd -> assignment option

  val isTautology     : bdd -> bool
  val isContradiction : bdd -> bool
  val equal           : bdd -> bdd -> bool
  val size            : manager -> bdd -> int
end
```

## Example

```sml
val m  = Bdd.manager 2
val x1 = Bdd.mkVar m 1
val x2 = Bdd.mkVar m 2

val true = Bdd.equal (Bdd.bddAnd m x1 (Bdd.bddNot m x1)) Bdd.bddFalse  (* x & !x *)
val true = Bdd.equal (Bdd.bddOr  m x1 (Bdd.bddNot m x1)) Bdd.bddTrue   (* x | !x *)
val 3    = Bdd.satCount m (Bdd.bddOr m x1 x2)            (* models of x1 | x2 over 2 vars *)

(* canonicity: two constructions collapse to one node id *)
val rebuilt = Bdd.bddOr m (Bdd.bddAnd m x1 x2) (Bdd.bddAnd m x1 (Bdd.bddNot m x2))
val true    = Bdd.equal rebuilt x1
```

Running [`examples/demo.sml`](examples/demo.sml) with `make example` prints:

```
BDDs over variables x1, x2, x3 (one shared manager):
  x1          satCount = 4, nodes = 3
  x1 & x2     satCount = 2, nodes = 4
  x1 | x2     satCount = 6, nodes = 4
  x1 ^ x2     satCount = 4, nodes = 5
  majority    satCount = 4, nodes = 6

Complement laws (canonical):
  x1 & !x1 = bddFalse : true
  x1 | !x1 = bddTrue  : true

Canonicity -- (x1&x2)|(x1&!x2) is the same node as x1:
  equal? true  (ids 2 = 2)

anySat of (x1 & x2 & x3):
  [x1=true, x2=true, x3=true]
```

## Build & test

Requires [MLton](http://mlton.org/) and/or [Poly/ML](https://polyml.org/).

```sh
make test        # build + run the suite under MLton
make test-poly   # run the suite under Poly/ML
make all-tests   # both
make example     # build + run the demo
make clean
```

## Installing with smlpkg

```sh
smlpkg add github.com/sjqtentacles/sml-bdd
smlpkg sync
```

Reference `lib/github.com/sjqtentacles/sml-bdd/bdd.mlb` from your own `.mlb`
(MLton / MLKit), or feed `sources.mlb` to `tools/polybuild` (Poly/ML).

## Layout

```
sml.pkg                                   smlpkg manifest
Makefile                                  MLton + Poly/ML targets
.github/workflows/ci.yml                  CI: MLton + Poly/ML
lib/github.com/sjqtentacles/sml-bdd/
  bdd.sig    BDD signature
  bdd.sml    ROBDD + hash-consing manager
  sources.mlb / bdd.mlb
examples/
  demo.sml   satCount, canonicity & sharing walkthrough
test/
  harness.sml / test.sml                  62 reference checks
  entry.sml / main.sml
tools/polybuild                           Poly/ML build wrapper
```

## Implementation notes

The unique table, id counter and `ite` memo table live in mutable refs inside
the manager, keyed by association lists (the bare basis ships no `Map`/`HashTable`,
and this library is **dependency-free** by design). `ite` does all the heavy
lifting — every connective is one `ite` call — and `mkNode` enforces the
*reduced* (`lo = hi` ⇒ skip) and *shared* (intern by triple) invariants that
make the diagrams canonical. `satCount` counts models with don't-care doubling
between variable levels, in `IntInf`; it raises `Overflow` only when the count
itself does not fit in an `int` (use `satCountInf` there). `anySat` exploits the fact that in a reduced BDD a node
is the constant-false function iff it *is* the false terminal.

## Tests

62 deterministic checks: terminal `satCount`/`size`, variable projections,
complement laws (`x & !x = false`, `x | !x = true`, `!!x = x`), `satCount` of
every connective over 3 variables (and the spec vector `satCount (x1 | x2) = 3`
over 2 variables), De Morgan as structural equality, canonicity (distinct
constructions sharing one node id, `ite` identities), `restrict`/`exists`/`forall`
cofactor laws and their out-of-range variables, counts beyond 32 bits, `anySat` (including don't-care handling and `NONE` for false),
and node sharing via `size`. Run `make all-tests` to verify identical output
under both compilers.

## License

MIT. See [LICENSE](LICENSE).

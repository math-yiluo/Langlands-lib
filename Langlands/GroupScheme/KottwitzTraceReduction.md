# From trace decomposition to norm stabilization

`Langlands.GroupScheme.kottwitzTraceReduction` proves
`KottwitzTraceReductionStatement`. It assumes `KottwitzTraceCondition`
for the filled Killing diagonals and derives `KottwitzRankSignNormCondition`.
The geometric decomposition itself is an input to this implication.

The main induction `KottwitzHilbert.TraceDecomposition.stabilize` shows
that a decomposition of index $r$ admits a linear stabilization of length
$k$ with $r=k+2z$ for an integer $z$. It applies over any characteristic-zero
nonarchimedean local field.

* Identical functions use the identity isometry. Coordinate changes
  use `LinearStabilization.reparam`.
* Direct sums use `LinearStabilization.sum` and add the parity witnesses.
* For transfer, equip the finite extension with the spectral local field
  structure from `LocalField.FiniteExtension`. Characteristic zero follows
  from injectivity of the algebra map. Apply induction over that field
  and descend with `LinearStabilization.transfer`, retaining the length.
* A division block uses `traceZeroStabilization`, which accounts for the
  parity of the reduced degree minus one.

Apply this result to the decomposition of the two filled diagonals. Add
the parity witness to the one supplied for the difference of split ranks.
Both diagonals are on the same finite coordinate space with its module
topology, so `LinearStabilization.continuous` applies with the two identity
homeomorphisms. The Killing diagonals themselves are unchanged.

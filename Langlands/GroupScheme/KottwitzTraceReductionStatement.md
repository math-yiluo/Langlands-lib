# Reducing the finite-place comparison to a trace decomposition

`Langlands.GroupScheme.KottwitzTraceReductionStatement` is the internal
implication from `KottwitzTraceCondition` to `KottwitzRankSignNormCondition`.
It isolates a geometric input about the two Killing forms in each local
inner class. It does not assert that input.

`KottwitzHilbert.TraceDecomposition r f g` compares functions on two vector
spaces over the same field. Its generating comparisons and operations are
as follows.

* The same function on both sides contributes zero. Independent linear
  changes of coordinates are allowed on the two sides.
* A direct sum adds the indices. Transfer along a finite field extension
  uses the same surjective base-linear functional on both values and leaves
  the index unchanged. This includes common nonzero scalar multiples by
  taking the extension of degree one.
* For a central division algebra of reduced degree $d$, compare the trace
  of the square on trace-zero endomorphisms of a $d$-dimensional space
  with the reduced trace of the square on reduced-trace-zero elements of
  the division algebra. This contributes $d-1$.

For each characteristic-zero nonarchimedean local field and connected
reductive group that is not quasi-split, the input asks for Killing
diagonals of equal length for the quasi-split inner model and the group,
in that order. Negate the nonzero coefficients and replace the zeros by
ones as in `KottwitzHilbert.filled`. The resulting functions must have such
a decomposition with index congruent modulo two to the model's split rank
minus the group's split rank.

This formulation comes from `LocalDivisionTraceComparisonStatement` and
the binary norm criterion. Each even degree contributes one pair of norm
forms and each odd degree contributes none. Preservation of the linear
traces permits restriction to their kernels. Transfer keeps a binary norm
pair by composing its value map with the transfer functional. These are
the operations needed to use the arithmetic calculation when several
trace-zero factors and common summands occur.

# Strict depth increase under Lie brackets

`strictLatticeBracket` proves `StrictLatticeBracketStatement` of
`FacetGradeKernelLieInputs`. This is a coordinate argument from the chart
axioms and the integral structure constants for charts normalized by the
same words.

The main estimate `Chart.splitBound_lie` is geometric. For two vectors
of depths at least `d` and `s`, it bounds the depth of their bracket
below by `d+s`. The proof expands each vector as its toral part plus
scalar multiples of the root vectors.

* Toral vectors commute. The bracket of the toral vector for `T` with a
  root vector for `α` is multiplication by `T(α)`. These identities follow
  in the pinned coordinates and are preserved by base change and the
  conjugation in the chart.
* For opposite roots the bracket is an integral multiple of the toral
  coroot vector. This vector satisfies the bound at zero because its
  character values are integers. For roots whose sum is a root the
  bracket is an integral multiple of the corresponding root vector.
  `splitModelGood_of_pieces` supplies a split chart normalized by the same
  words, so both integral comparisons in `FacetSplitChartRelations` apply.
  If the sum is neither zero nor a root, its weight space is zero.
* In the two potentially nonzero cases the depth bound on the bracket
  of unscaled root vectors is the sum of the two root values at the
  position. The two coefficients then add their valuation bounds.
  The split bound is closed under finite sums.

Finally `Chart.Coordinates.exists_lattice_of_mem_strict` places the
strict depth-zero argument at some weak depth `δ > 0`. Extension of
scalars preserves the bracket. The geometric bound and
`Chart.Coordinates.splitBound_iff` now give weak depth `d+δ` for the
rational bracket, hence strict depth `d`.

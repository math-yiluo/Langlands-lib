# Permuted sections and ordered pairs

Fix a Gram contour, a nonempty cuspidal tuple with each realization trivial
on the split centre, and a section of that tuple. Assume compactness of
the additive adelic quotient. `exists_permutationSpan_le_datumCoefficientSpace`
proves that for each permutation there is a chamber threshold such that
the span of the permutation outputs lies in `datumCoefficientSpace` for
the permuted tuple. Here every ordered real gap in the singleton parameter
must exceed the threshold. The statement includes arbitrary imaginary
coordinates.

The proof takes the larger of two bounds. `exists_permutationSpan_le`
gives target automorphy. For compact-uniform domination,
`exists_datumPermutationDominated` supplies a regularity threshold and
`exists_gap_regularAt` turns it into a gap bound. The singleton-chart
formula identifies the parameter with the Gram contour point and imaginary
translation preserves regularity. Each generator now satisfies
`datumPermutationOperator_mem_datumCoefficientSpace`. Submodule closure
handles the span, and the matrix recognition theorem gives
`hasPermutedSections`.

`HasOrderedPairClearing` requires the two-block pointwise clearing condition
for the realizations in each pair of original positions $i<j$, with the
second realization dualized in the two-block convention. Its theorem
`initial` also assumes the coroot chart. It combines `hasPermutedSections`
with `HasAdjacentClearing.of_permutedSections` and the adjacent-step
induction `HasAdjacentClearing.initial`, giving the initial inversion
product condition for the source labels. The two-block analytic condition
remains a hypothesis of this implication.

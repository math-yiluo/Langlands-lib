# Recognizing cuspidal sections by compact tests

`datumCoefficientSpace` is the submodule of automorphic functions on the
standard family for which each normalized Levi slice at a compact point is
in the span of products of the specified cuspidal coefficients. This is a
linear condition since normalization multiplies evaluation by a fixed
scalar at each Levi point.

`datumAutomorphicSpace_matrix` gives the other four conditions of
`IsCuspidalDatumSection` after passing to matrices. The comparison of plot
smoothness with manifold smoothness and `contMDiff_iff_mem_smoothFunctions`
identify the archimedean slices. Pulling the level back by the finite
adelic equivalence gives a matrix level. The full maximal compact has
finite-dimensional orbit span by
`finiteDimensional_compactRightTranslateSpan_of_adelicSmooth`, and
precomposition with the inverse matrix equivalence takes this span onto a
space containing all the required translates. The block-index description
of the radical gives matrix unipotent invariance. Consequently every member
of `datumCoefficientSpace` gives a cuspidal section in matrix coordinates.

For a compact additive adelic quotient and realizations trivial on the split
centre, `mem_datumCoefficientSpace_of_tests` reduces the slice condition on
an automorphic function to `HasBlockCoefficientTests` at each compact point.
Continuity, the matrix level and compact finiteness give reproducing block
averages, so the tensor reconstruction theorem applies. In particular,
`DatumGramContour.datumPermutationOperator_mem_datumCoefficientSpace` applies
this criterion to the permutation of an input cuspidal section under the
hypotheses of compact-uniform domination and automorphy of the output.
The block tests come from `datumPermutationOperator_hasBlockCoefficientTests`.

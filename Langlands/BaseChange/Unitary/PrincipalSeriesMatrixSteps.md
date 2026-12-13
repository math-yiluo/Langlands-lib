# Spherical induction in a matrix chart

`MatrixChart.HasElementarySteps` requires representatives for a product of
permutations with an elementary left factor, a compatible homeomorphism of
radicals and the rank-one spherical integral. The inverse product must reverse
the given positive entry, and the remaining factor must preserve the blocks.

For any nonidentity Weyl class, `exists_left_descent` selects the entry. Its
reflection preserves blocks, so removing that reflection also preserves blocks.
`exists_root_iff_of_positive` gives the corresponding root. The singleton
inversion calculation and `mapsRoot_elementary` provide the root transport and
kind identity, completing the hypotheses of `IsIwasawa.SphericalStep`.

`MatrixChart.sphericalCFunctionStatement` applies the induction of
`PrincipalSeriesSphericalInduction` to these steps. The regular positive vector
comes from `exists_regularPositive`. Each intertwining radical is closed in the
unipotent radical, so the limit of compact subgroups property descends by
`IntegralIdentification.isLimitOfCompactSubgroups_of_le`, giving unimodularity.

For the full group the representatives are the permutation matrices. The
product homeomorphism follows from `IsElementaryEntry.radicalProduct` and
`IsElementaryEntry.factorsRadical`. The integral follows from
`MatrixChart.hasSphericalIntegral_elementary` with `hasCorootParameter_full`.
`full_sphericalCFunction` combines the induction with existence of matrix root
data. A linear order chosen on the finite set of components is used only in
the proof to orient the paired indices.

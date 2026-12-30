# Comparison of the twisted chamber weights

`blockComparison` proves `BlockComparisonStatement`. It assumes existence of a
weight block separately for each eligible open subgroup. The argument derives
the two remaining conclusions of `BlockRegularityStatement` from the defining
conditions of these blocks.

## Ambient characters

The restriction of characters to the Levi is independent of the chamber
because the composite inclusions agree. Consequently `leviHeightLinear` has
the same value in every chart. Relativity of each forward and opposite
fraction, together with the characterization in `RationalChambers.relative`,
puts its numerator and denominator supports in the kernel on which an ambient
twist has phase one. The phase addition formula now preserves every Laurent
sum, including at zeros of its denominator. This proves invariance of the
whole shifted family. Indices outside the parabolics have zero maps by the
block conditions.

## Inclusion of fixed spaces

For nested levels, take the inclusions of fixed spaces at the base and at a
chamber. `StandardIntegral.compare` applies in both orders, using the common
compact subgroup and both Iwasawa factorizations. The forward and opposite
operators thus commute with the inclusions up to constants \(c,d\ne 0\),
respectively. These constants can depend on the chamber but are independent
of the parameter.

`WeightBlock.compare_chamber` carries out the cancellation. Intertwining an
invertible map up to a scalar gives the inverse relation with reciprocal
scalar. In the factor \(J(0)^{-1}J(\ell)\) the two scalars cancel. The product
of an opposite and a forward map has scalar \(dc\), so its value at zero
cancels the scalar for the inverse product at \(\ell/2\). Only the three
indicated arguments are needed. The lemma allows different blocks and
different torus parameters.

For a parameter in both open regular sets, continuity of the shift ensures
that the displaced arguments remain in the two sets near zero. This gives
`chamber_germ` for each chamber. In `WeightBlock.compare_weight`, finiteness
makes the relations simultaneous. They pass through the finite sum with the
inverse theta factors. `WeightedReal.regularWeight` gives the two norm limits,
and density of the common theta domain ensures uniqueness of the limit.
Evaluation on a fixed vector and application of the inclusion are continuous.

Finally the common regular set is dense. Both rational block weights are
continuous by `WeightBlock.Regular.continuous_weight`, so the inclusion
identity holds everywhere. For two arbitrary levels use existence at their
intersection. Equal sections have equal coordinates there by injectivity,
and the two nested comparisons give the required equality of weighted
sections at every parameter.

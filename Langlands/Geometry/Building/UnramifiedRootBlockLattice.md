# The root-block summands of the generic Lie lattice

For a character of a torus acting on an affine group over a field by
conjugation, `otherRayWeightSum` is the sum of the weight spaces indexed by
characters outside the positive integral ray of that character. For a split
torus and smooth ambient group, the weight spaces are independent.
`disjoint_positiveWeightSpan_otherRayWeightSum` applies this independence to
the ray and its complement.

`MaximalUnramified.BuildingData.inf_rootLieSpace_eq_of_iSup` works with a
submodule written as a sum of a zero-weight summand and one submodule for each
indivisible root block. Each block summand must be contained in its block
weight space. Distinct indivisible roots have disjoint positive integral rays
by the opposite root factor pairs, and zero belongs to none of those rays.
Consequently all summands other than the chosen block lie in the pullback of
its complementary weight sum through `GenericLie.equiv`. A vector of the
original submodule that lies in the chosen block space then has zero
complementary component. Its intersection with that block space equals the
chosen summand.

`mem_rootBlockSubgroup_iff_of_points` uses an equality of the filtered block
set with a subgroup of rational points, as furnished by a smooth block
model. Taking the subgroup closure therefore gives the same membership test
as the original two-factor block.

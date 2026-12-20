# Constructing the internal grading

`Langlands.Ngo.Support.cupGrading` proves `CupGradingStatement`.
Define $H_i$ as the range of the inclusion of the shifted Hom group of
degree $i$. Addition preserves this range because the inclusion is
additive. Since the algebra map is `cupScalar` by hypothesis,
multiplication by a scalar preserves it by `CupScalar.scalar_eq` and
`ShiftedEnd.degreeZero_mul_incl`, which express scalar multiplication as
composition with a shifted endomorphism of degree zero.

For any family with the specified ranges, `CupGrading.internal` constructs
the inverse of the map from the direct sum of the subspaces to the ring.
On each original summand take its inclusion with codomain restricted to
the corresponding subspace, then include that subspace in the new direct
sum. Both inverse identities reduce to individual summands by additive
extensionality. For the identity on the new direct sum use the range
description to lift an element of the subspace to the original summand.
The unit lies in degree zero by definition, and `ShiftedEnd.incl_mul`
gives the addition of degrees.

`ProperCup.cupPullback_incl` sends a homogeneous representative to one of
the same degree. Finally, on a proper scheme `CupScalar.incl_smul` makes
the compact inclusion linear. Its restriction of codomain to $H_i$ is
bijective by the degreewise proper equivalence, injectivity of the direct
sum inclusion and the range description of $H_i$.

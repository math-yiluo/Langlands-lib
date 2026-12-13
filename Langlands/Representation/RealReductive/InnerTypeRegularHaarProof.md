# Conullness of regular elements on the full group and the norm-one group

`innerTypeRegularHaar` proves `InnerTypeRegularHaarStatement` for a linear
real reductive group of inner type.

Use the exponential charts and the tangent Lie algebra identification from
`RealReductiveHarishChandraClass`. Equality of the shifted characteristic
coefficients identifies the generalized fixed dimension of the tangent
adjoint action at `g` with the trailing degree of the characteristic
polynomial of `Ad(g) − 1` on the concrete Lie algebra. The theorem
`measure_zero_not_isHarishChandraRegular_of_harishChandraClass` shows that
almost every element minimizes this dimension over the whole group.

An exponential on a regular Lie algebra line attains the Lie algebra rank
by `eventually_charpoly_adjointDifference_natTrailingDegree_eq_rank`.
The reverse inequality holds on all components by
`rank_le_natTrailingDegree_of_innerType`. Thus the coefficient at the
rank is the nonzero trailing coefficient almost everywhere. By
`weylDiscriminant_eq_coeff_adjointDifference_at_rank` this coefficient is
the Weyl discriminant, giving `ae_isRegular_of_innerType`.

Apply the same theorem to the reductive structure on the norm-one group,
which is of inner type by `zeroReductive_isInnerType`. The equivalence
`isRegular_zeroReductive_iff` transfers the conclusion to the ambient
discriminant restricted to this subgroup.

# The multiplier-one Harris Lie group

The group `normOneUnitary σ` consists of points of `normOne σ` whose
multiplier is one. The norm-one matrix charts restrict to this open subgroup
in `normOneUnitaryChartedSpace`. The multiplication and inverse are smooth in
these charts because their composites with the open inclusion are the
restrictions of the ambient smooth operations.

The inclusion has identity derivative in the restricted charts at every point.
At the identity this derivative is a Lie algebra isomorphism by
`groupHomTangent_lie_of_separating` and separation by smooth functions.
Applying the chain rule to conjugation shows that the tangent adjoint maps
agree under that identification. In particular they have the same generalized
fixed-space dimensions at multiplier-one points. A Harris regular semisimple
point is regular in `normOne σ` by `isHarishChandraRegular_normalized`, since
normalization fixes a norm-one point. Restricting the comparison of dimensions
to the multiplier-one subgroup gives `isHarishChandraRegular_normOneUnitary`.

The Harish-Chandra class conditions are inherited from
`isHarishChandraClass_normOne`. The tangent Lie algebra isomorphism carries
the solvable radical and centre across. The complex brackets agree by
bilinearity and the bracket formula on simple tensors, so the ambient products
of complex adjoint exponentials also apply in the multiplier-one group.
The multiplier-one group is the identity component by
`connectedComponent_normOne`, so it is connected and its identity-component
derived subgroup maps isomorphically to the ambient one. The isomorphism
identifies their centres, yielding the finite-centre condition.

These are consequences of the norm-one manifold, regularity, and
Harish-Chandra class results in `HarrisNormOneTemperedManifold`,
`HarrisNormOneHarishChandraRegular`, and `HarrisNormOneHarishChandraClass`.

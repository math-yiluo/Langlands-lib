# Lifting a compatible Lie action through coinduction

For pair modules `F` and `V`, `IsCovariantAction F V b` says that the
bilinear operation `b` of `F` on `V` is equivariant for the compact group
and satisfies the Leibniz rule for the Lie algebra. This internal construction
is useful when `F` is an ideal whose action must be added to a coinduced module.

Given a right adjoint value `U` with counit `e` to `D`, `liftAction` lifts a
covariant operation on `D` by the restriction of `F` to one on `U`, provided
the tensor product of `F` with `U` fits the test universe and the target
pair's tangent curves start at the identity. Apply the adjunction to the map
on this tensor product given by acting on `e x` with the first factor.
Currying the resulting intertwiner gives the required operation.

By `IsRightAdjointValue.detects_family`, a family in the kernel of the counit
vanishes if its span is stable. The inclusion of the span and the zero map
then have identical composites with the counit, so uniqueness identifies
the two.

For a bracket operation on `F` satisfying covariance, the differences in the commutator
identity span such a stable space by the Leibniz rule. If the coefficient
action satisfies that identity, the counit kills the differences. This proves
`action_commutator`. Applying the same argument to the differences in the
intertwining identity proves `action_intertwines` for maps into the coinduced
module.

# The cameral root condition at the identity

The comparison in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§2.4, gives the infinitesimal comparison used in §3.8 on the disc.
This module starts with an isomorphism on affine tests from a group
scheme on the toral quotient to `Cameral.rootFunctor`. It proves
the properties of the resulting inclusion into the fixed Weil functor
that are needed for the generic fibre and the Lie calculation.

After any base change to \(S\), a fixed Weil point over the dual numbers
of \(S\) reducing to the identity satisfies the root condition. To see
this, restrict scalars to the original base. Write \(f\) for reduction
and \(g\) for the inclusion of \(S\). Each \(z-g(f(z))\) has square
zero. On the tensor product with the cover algebra, a ring map to a
field kills every pure tensor with such a second factor, since that
tensor also has square zero. By additivity its value on any tensor
is unchanged by applying \(g\circ f\) to the second factor.
Consequently all character values of the given point become one at
field points. This proves `Cameral.mem_rootPoints_dual`, in particular
at the reflection fixed points.

`FixedWeil.tangentComparison_base` transports injectivity and lifting
over the identity through the affine-point and fixed Weil base-change
isomorphisms. Applied to the root inclusion it gives
`Cameral.tangentComparison_root`. On the disc, `arcRootComparison`
is the pullback of the composite with this inclusion, and
`tangentComparison_arcRoot` specializes the lifting result.
For a finite root index set in good characteristic, if the arc has
nonzero discriminant, `isIso_arcRootComparison` gives invertibility
on the generic fibre by `Cameral.isIso_inclusion` and `isIso_arcComparison`.

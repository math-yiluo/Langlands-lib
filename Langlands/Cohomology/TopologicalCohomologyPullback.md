# Pullback on ordinary cohomology of topological module sheaves

For a continuous map \(f:X\to Y\) and a commutative coefficient ring
\(R\), `sectionsPullback` is the natural map from global sections of
an \(R\)-module sheaf to global sections of its inverse image. The
inverse-image and direct-image adjunction gives the map by its unit.
The global sections of a direct image are the global sections of
the original sheaf because the inverse image of the largest open
is the largest open.

The inverse-image functor preserves finite limits by the topological
sheaf pullback result used in
`Langlands.DeligneFormalSpace.inverseImage_preservesFiniteLimits`.
It also preserves colimits by adjunction. The resulting exact
functor gives the derived comparison from
`DerivedPlusExactSource.derivedComplexComparison`. Applying
cohomology in degree \(n\) and conjugating by
`DerivedPlus.homologyNatIso` gives `cohomologyPullback` on the
prescribed `ordinaryCohomology` functors.

The identity and composition comparisons of inverse images come from
uniqueness of left adjoints to the corresponding direct images.
Their adjunction units give the identity and composition laws on
ordinary sections. The exact-source derivation laws and naturality
of `homologyNatIso` give `cohomologyPullback_id` and
`cohomologyPullback_comp`.

A morphism from the inverse image to a new coefficient sheaf
postcomposes the pullback in `cohomologyPullbackMap`.
`cohomologyPushforwardMap` takes the adjoint coefficient morphism
into the direct image. The composition law in the direct-image
convention sends coefficient maps \(A\to f_*B\) and \(B\to g_*C\)
to \(A\to f_*B\to f_*g_*C\). Naturality of the adjunction
identifies that composite with the inverse-image coefficient
map used in `cohomologyPullbackMap_comp`.

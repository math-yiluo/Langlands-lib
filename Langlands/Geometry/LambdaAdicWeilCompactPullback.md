# Proper pullback and ordinary derived pushforward

`compactPullback_comp_properIso` computes the compact pullback after the proper
comparison to ordinary pushforward. The proper trace is expressed as the
direct-image comparison followed by the adjunction counit. Naturality and the
triangle identity reduce the compact pullback to the adjunction unit followed
by the composition isomorphism for ordinary direct images.
`compactPullback_comp_properIso_hom` passes this equality to the ambient
derived category using the pushforward and pullback compatibility isomorphisms
for bounded constructible complexes.

`pointPullback` and `derivedPointPullback` are the direct-image pullback maps on
modules and complexes. Their adjunction characterizations identify
`derivedPointPullback` with `Functor.rightDerivedPullback` followed by the
comparison from degreewise exact inverse image to its left derived functor.
These are categorical consequences of the `weil-conjectures` proper
comparison, trace, and derived adjunction constructions used in the operator
comparison of Joint 5 of the
[λ-adic bridge note](../../notes/geometry/lambda-adic-weil-sheaf-bridge.md).

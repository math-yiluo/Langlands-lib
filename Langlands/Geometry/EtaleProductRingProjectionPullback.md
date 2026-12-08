# Étale pullback and projection to a coefficient factor

Projection from a product ring to one of its factors agrees with
coextension. Coextension of section modules is compatible with
precomposition along an étale map of sites. It therefore commutes
with restriction of étale sheaves and with the restriction map on
terminal-object sections. The section comparison transfers this
identity to the global-section functors.

The cohomology comparison uses injective resolutions. Restricting
a resolution and coextending it gives the same complex as doing
these operations in the other order, with the same degree-zero
augmentation. The comparison on these two resolutions is induced
by the identity of the complexes. The section square commutes in
every degree of the resolution, so exactness of projection and
naturality of its homology comparison give the cohomology square.

Transporting this result along the natural isomorphism between
projection and coextension gives
`cohomologyFactorProjectionIso_cohomologyMap`. Naturality adds a
coefficient transition on the restricted sheaf. The canonical
isomorphism between restriction and geometric inverse image
then gives the same comparison for `cohomologyPullbackWithCoefficients`.

# Restriction on condensed module sections

`moduleSections` forgets the module structure on the pro-étale sheaf before
taking global sections. The identification of sections under direct image
and the unit of the inverse-image adjunction give
`moduleSectionsToUpperStar`. The proof records restriction's compatibility with
composition, equality of maps, and inverse image along an isomorphism.

Under the canonical trivialization of inverse image by absolute Frobenius,
restriction on sections is the identity. The proof of
`moduleSectionsToUpperStar_absFrobenius` passes to the adjoint mate and uses
the section formula for the canonical trivialization of direct image. It
then combines the factorization of Frobenius with the composition and
isomorphism formulas. `moduleSectionsToUpperStar_frobenius` expresses this
comparison as an equality of natural transformations for the inverse image
identified with direct image along the inverse isomorphism.
`moduleSections_pointPullback` identifies pullback of a direct image with the
same restriction after comparison of sections.

These computations use the adjunction and absolute Frobenius isomorphisms of
`weil-conjectures`. The Frobenius trivialization implements the comparison of
inverse images of Deligne, *La conjecture de Weil. II*, §1.1.14, as used in
Joint 5 of the
[λ-adic bridge note](../../notes/geometry/lambda-adic-weil-sheaf-bridge.md).

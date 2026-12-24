# Lifting the common representatives at a fixed twist

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4,
pp. 153–154, uses (3) to choose common representatives and then passes
to the simply connected cover in (5). The ambient connected centralizer
and its cover may depend on the twist. `CommonTwists.Attached.CoverMap`
records a face, the compatibility of the position, a centralizer cover
for that face and an isomorphism from the common covering Levi to the
Levi in this cover. Its square commutes over the smaller Levi.

`comp` pastes this square with the Levi square in the cover and the face
inclusion. `difference` differentiates the composite. Equivariance moves
the rational adjoint action inside the differential of the smaller Levi
inclusion. Every translated representative belongs to the projection
locus, so the right inverse identity for the shifted projection gives
the difference exactly as the image of the shift vector. This identity
does not require centrality.

Given regular torus witnesses in the ambient cover, `representatives`
and `alignment` use the common refined index and its identity equivalence.
The characters are parameters. If the image of the shift vector is central
in the ambient Lie algebra, `lifts` follows by bracketing the difference
identity with an arbitrary vector. Construction of the cover isomorphism,
regularity and centrality are separate geometric inputs.

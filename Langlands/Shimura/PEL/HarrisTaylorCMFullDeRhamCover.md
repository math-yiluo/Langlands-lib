# Translated ball cover and de Rham resolution

The module works with the double quotient `cmHarrisComplexPoints D C U` of
`X × G_f` by the rational similitudes and the finite level subgroup. Here `X = G(ℝ)/K∞`
and `G_f = G(𝔸_f)`. This is the double quotient appearing in the complex uniformization of
Harris and Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties* (2001),
§III.1, p. 92.

The space of the cover is `Ball × (G(ℝ)_disc × G_f)`, where `Ball` is the open negative ball
in `ℂ^r` and `G(ℝ)_disc` is the real group with the discrete topology. If `φ` is the
inclusion `harrisBallDomainMap` into `X`, the cover map `cmHarrisFullCoverProjection` sends
`(z,t,g)` to the class of `(t · φ(z),g)`. The map to `X × G_f` before taking the quotient is
continuous and open because each frame `t` gives a continuous open embedding of the ball.
It is surjective because every point of `X` is a translate of the base point.

The labels are `((γ,k),p)` with `γ` rational, `k` in the finite level subgroup and `p` in the
positive real subgroup. The homomorphism `harrisPositiveUnitaryProjection` divides `p` by its
positive split central scalar. That scalar belongs to `K∞` and acts trivially on `X`, so the
norm-one factor of `p` acts on the ball compatibly with `p` acting on `X`. The label sends
`(z,t,g)` to `(p · z, γℝ t p⁻¹, γ_f g k⁻¹)`, with the ball action understood through this
norm-one factor. Related points project to the same point of the double quotient. Conversely,
given a rational and finite relation between their images, equality of positive cosets
implies that `t'⁻¹ γℝ t` is positive. Taking this element as `p` gives the required relation
on the cover. This uses `harrisPositiveCoset_translate` and the injectivity of `φ`.

For division data, `hasFreeSlices_cmHarrisFullCoverProjection` uses the arithmetic component
charts and their quotient covering maps. A slice consists of one frame, a sufficiently small
ball, and one finite level coset. The finite relation puts the rational element in the
component subgroup at that coset. The real relation gives the action of its component lattice
element on the norm-one domain. Disjointness of its translates of the small neighbourhood
forces the rational element to be the identity, and equality of frames then forces `p = 1`.
Points over the same ball coordinate in this slice are related by finite level translations.

The action on a coefficient space is through the rational component of the label. The free
slices give the quasi-isomorphism `quasiIso_cmHarrisFullFormResolution` from the equivariant
locally constant sheaf to the equivariant smooth form complex for complete normed coefficient
spaces. They also give compact-softness of each form sheaf. Compactness and Hausdorffness
give acyclicity for ordinary global sections. The resolution comparison
`cmHarrisFullDeRhamIso` therefore identifies the cohomology of the global form complex with
ordinary cohomology of the equivariant locally constant sheaf.

# Transport of self-dual Haar measures for pairings

Two additive homeomorphisms can intertwine the two arguments of a symmetric
self-dual bicharacter. If they give the same pushforward of the source
self-dual measure, Fourier inversion for that pushforward follows by changing
variables once with each homeomorphism. Uniqueness of the self-dual measure
identifies it with the target measure.

`pairingSelfDualMeasure ψ B` is the value of `selfDualMeasure` at the
bicharacter `(x, y) ↦ ψ (B x y)` attached to a bilinear pairing `B` on a
topological vector space and a nontrivial continuous unitary additive
character `ψ`. `selfDualMeasure` is a total definition: it chooses an additive
Haar measure satisfying double Fourier inversion `ℱℱφ = φ(-·)` for every
Schwartz–Bruhat function `φ` (every element of `schwartzBruhatSubmodule V`)
when such a measure exists, and returns the zero measure otherwise. A Haar
measure of this kind exists for a symmetric nondegenerate pairing on a
finite-dimensional space over a nonarchimedean local field, when the space
carries its module topology and Borel σ-algebra: there
`isSelfDualBicharacter_pairingCharacter` gives a self-dual bicharacter and
`isAddHaarMeasure_selfDualMeasure` gives the Haar property. It does not exist,
for example, for the zero pairing on `ℚ_p` with its usual topology and Borel
σ-algebra: the Fourier kernel is then identically one, so the double transform
of every test is constant, while the reflected indicator of `ℤ_p` is a
nonconstant test.

The two transport theorems are stated over a nonarchimedean local field `F`,
for finite-dimensional `F`-vector spaces `V` and `W` with their module
topologies and Borel σ-algebras, symmetric nondegenerate bilinear forms `B` on
`V` and `B'` on `W`, and a linear isomorphism `e : V ≃ W`. Their conclusion is
that the pushforward of `pairingSelfDualMeasure ψ B` along `e` equals
`pairingSelfDualMeasure ψ B'`.

For these symmetric nondegenerate bilinear forms in linear coordinates, one
homeomorphism is the coordinate isomorphism and the other also includes the
change of pairing in one argument. When that change has unit determinant
modulus, `map_linearEquiv_addHaar` gives equality of the pushforwards. Thus the
coordinate isomorphism transports the self-dual measures defined with one
additive character
(`map_selfDualMeasure_pairing_of_modulus_eq_one`). This allows volume comparisons using determinants of
pairings in tangent coordinates. In particular, equal Gram determinants in
corresponding bases force the change of pairing to have determinant one, so
the coordinate isomorphism carries `pairingSelfDualMeasure ψ B` to
`pairingSelfDualMeasure ψ B'` (`map_selfDualMeasure_pairing_of_det_eq`).

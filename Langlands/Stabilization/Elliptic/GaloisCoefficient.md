# Centre models and the Kottwitz coefficient of an extension datum

The module `Langlands.Stabilization.Elliptic.GaloisCoefficient` gives the central
coordinates needed for the coefficient of an elliptic endoscopic datum given in the Galois
form of `Langlands.Stabilization.Elliptic.GaloisDatum`, that is, an
`ExtensionDatum L` for a matrix L-group `L` over `Γ = Gal(F̄/F)`, where `F` is a number field.
It compares these coordinates with the global data `GlobalData` of
`Langlands.Stabilization.Coefficient.Global` for the auxiliary datum `D.auxiliary`.

## Source

Kottwitz's stable trace formula weights the elliptic endoscopic triple `(H, s, η)` by

  `ι(G, H) = τ₁(G) τ₁(H)⁻¹ λ⁻¹`,

where `τ₁` is the relative Tamagawa number `τ(G)/τ(G_sc)` and `λ` is the order of
`Aut(H, s, η)/H_ad(F)` (R. Kottwitz, *Stable trace formula: elliptic singular terms*,
Math. Ann. 275 (1986), 9.4, recalling §8 of the 1984 paper; source id
`kottwitz-1986-elliptic-singular-terms`). The Library defines this as
`kottwitzCoefficient A = A.G.tau * A.H.tau⁻¹ * (Nat.card Out)⁻¹` for
`A : GlobalData F E`, where `A.G.tau` and `A.H.tau` are the relative Tamagawa factors in
the character coordinates of the dual centres `Z(Ĝ)` and `Z(Ĥ)` (structure
`CentreModel`), and the group `Out` of the datum has the role of `λ`. A `CentreModel p B Z`
consists of a finitely generated ℤ-module `M` with a smooth action `ρ` of `Γ`, an
isomorphism `eval` of `Z` with the characters of `M`, which is a topological embedding,
and the condition that the conjugation by each `b ∈ B` on `Z` is `ρ (p b.2)` in these
coordinates.

In the Galois form, `Ĥ` and `Z(Ĥ)` are acted on by the extension `𝓗 = D.group`, a
subgroup of `GL_n(ℂ) × Γ` that maps onto `Γ` and has no section in general. The action of
`Γ` on `Z(Ĥ)` is Kottwitz's action through the outer action `ρ` (§7 of the 1984 paper):
an element of `Ĥ` acts trivially on `Z(Ĥ)`, so the conjugation by any lift of `σ ∈ Γ`
gives the same automorphism. The module therefore takes both centre models over `Γ` itself,
with the identity projection. The comparison with `GlobalData`, whose base is the base
group of the datum (here `𝓗`, through `D.auxiliary`), is a change of base along the
projection of `𝓗` and does not change the factors `τ`.

## Contents

- `out_finite' D hA hU`: `Out D` is finite and `|Out D| ≤ n ^ n` when `ᴸG` is algebraic
  and `Ĝ` has no nontrivial normal unipotent subgroup. It is `out_finite` of
  `GaloisDatum` with its hypothesis `UntwistedOutFiniteStatement` supplied by the
  Library's proof `UntwistedOutFiniteProof.untwistedOutFinite`.
- `Coordinates D`: a centre model `G` of `Z(Ĝ) = center L` for the conjugation action of
  `ᴸG = L.group`, and a centre model `H` of `Z(Ĥ) = D.centre` for the conjugation action of
  `𝓗 = D.group`, both over `MonoidHom.id Γ`.
- `value D C = C.G.tau * C.H.tau⁻¹ * (Nat.card (Out D))⁻¹`, the coefficient
  `τ(G) τ(H)⁻¹ |Out|⁻¹`.
- `liftCentre D C`: a centre model over `Γ` for a subgroup `B` of `GL_n(ℂ) × Γ` becomes a
  centre model over the projection of `𝓗` for the preimage of `B` in `GL_n(ℂ) × 𝓗`; the
  module, the action and the characters are unchanged.
- `descendCentre D hp C`: conversely, a centre model over a homomorphism `p` equal to the
  projection of `𝓗` descends to `Γ`. Each element `(g, σ)` of `B` is the image of some
  `(g, e)` with `e ∈ 𝓗` over `σ`, by surjectivity of the projection.
- `dictionary D he C : GlobalData F D.auxiliary` for an elliptic `D` (`he : D.IsElliptic`):
  ellipticity of the auxiliary datum comes from `isElliptic_iff`, the cocycle is
  `cocycle ∘ projection`, the projection is the projection of `𝓗` (continuous, and dense
  since surjective), the two centre models are lifted by `liftCentre`, and the twisting
  data are trivial (`pull` and `θ` are identities), since the L-group of the auxiliary
  datum is untwisted. `dictionary_projection` records the projection.
- `comparison D he C`: the dictionary has the factors `C.G.tau` and `C.H.tau`, and
  `kottwitzCoefficient (dictionary D he C) = value D C`. The orders of `Out` agree through
  `outEquiv : Out D ≃* Out D.auxiliary`.
- `coordinatesOf D A hp`: global data `A` of the auxiliary datum whose projection is the
  projection of `𝓗` (`hp`) give coordinates of `D`, by `descendCentre`; and
  `comparison_of_projection` states that `A` and `coordinatesOf D A hp` have the same
  factors and that `kottwitzCoefficient A = value D (coordinatesOf D A hp)`.

### Split data

For an endoscopic datum `E` of `L.untwisted` with a section, `ofSplit hW E` is the
corresponding extension datum (here `hW : HasSmallOpenSubgroups Γ`).

- `idCentre hp C`: a centre model over a homomorphism `p : Γ →* Γ` equal to the identity
  is a centre model over the identity.
- `splitCoordinates hW E A hp`: global data `A : GlobalData F E` with identity projection
  give coordinates of `ofSplit hW E`.
- `comparison_split`: `A` and `splitCoordinates hW E A hp` have the same factors and
  `kottwitzCoefficient A = value (ofSplit hW E) (splitCoordinates hW E A hp)`. The orders
  of `Out` agree through `splitOut : Out (ofSplit hW E) ≃* E.Out`.

Together, `comparison` and `comparison_split` say that `value` computes the Library's
`kottwitzCoefficient` both for the Galois form and for split data whose base is `Γ`.

## Proofs

All comparisons hold because the factors `τ` are defined from the module `M` and the
action `ρ`, which the changes of base keep, and the orders of `Out` are compared through
the multiplicative equivalences `outEquiv` and `splitOut`. The field `action` of a centre
model is the only part that changes; the proofs rewrite the second coordinate along the
projection (`liftCentre`), choose a preimage under the surjective projection
(`descendCentre`), or rewrite `p` to the identity (`idCentre`).

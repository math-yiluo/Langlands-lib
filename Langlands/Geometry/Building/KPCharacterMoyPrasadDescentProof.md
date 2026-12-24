# Descent of the geometric-character Moy–Prasad groups

`Langlands.Geometry.Building.characterMoyPrasadDescent` proves
`CharacterMoyPrasadDescentStatement` from `KPCharacterMoyPrasad`. The other
imports in `Langlands.Geometry.Building` are `KPMinimalCongruentMoyPrasadDescent`,
`KPMoyPrasadProductLift` and `KPMoyPrasadUnramifiedLiftTransportProof`.

Let `P` satisfy `ParahoricBuildingData.SatisfiesApartmentAxioms` over a
nonarchimedean local field `F`. Write `ι` for the map on points to the maximal
unramified extension and `j` for the inclusion of the rational centralizer.
For any compatible special apartment lift `L`, put
`U(x,r) = L.buildingData.moyPrasad L.centralizer_isTorus (L.e x) r`.
Here `x` is in the rational apartment and `r` is nonnegative in the normalized
base-field scale. Write `Zᵣ` for the filtration `P.characterCentralizerFiltration hP`
at `r`, and `H(x,r)` for its `moyPrasad` group.

The lemmas below belong to
`ParahoricBuildingData.UnramifiedComparisonTorus.ApartmentLift` except where
specified otherwise.

## Compatibility of lifts

`MaximalUnramified.BuildingData.map_characterMoyPrasad_comparison` transports
the subgroup along an isomorphism respecting the split torus. The root part
uses `map_sharpFiltration_comparison`. For the torus, transport the geometric
character conditions along the centralizer isomorphism and compose with its
inclusion. For two apartments representing the same point,
`characterMoyPrasad_eq_of_isSameBuildingPoint` in the same namespace cancels
the resulting inner automorphism using equivariance in
`MaximalUnramified.localMoyPrasadGroupProperties`.
Applying `identityMapsMoyPrasadLift` with `moyPrasadUnramifiedLiftTransport`
gives `characterMoyPrasad_eq_chosen`, equality of the upstairs groups for
`L` and the chosen lift. Thus `comap_characterCentralizer_eq` identifies
`j⁻¹(ι⁻¹U(x,r))` with `Zᵣ` for every lift and every `x`.

## The two inclusions

`comap_characterMoyPrasad_eq` proves `ι⁻¹U(x,r) = H(x,r)`.
The inclusion of `H(x,r)` follows on centralizer and root generators by the
preceding identity and `isRationalMoyPrasadFamily_character`. For the other
inclusion at zero use `comap_moyPrasad_zero` and the parahoric formula.

At positive depth the proof adapts the ordered factor argument of
`KPMinimalCongruentMoyPrasadDescent`. It uses factor separation for the
geometric-character groups themselves, the fifth clause of
`localMoyPrasadGroupProperties`.

1. Move `x` by a small regular displacement into a chamber. The root-value
   changes are bounded by the positive depth, and the torus filtration is
   antitone. This puts the inverse image inside the chamber Iwahori.
2. Factor the rational element in that Iwahori as a negative root product,
   a centralizer element and a positive root product using a generic
   cocharacter. Extend the three factors. Their signs and Levi membership
   give separate membership in `U(x,r)` at the **original** point. The middle
   factor descends by the centralizer identity.
3. For each sign use indivisible roots ordered by strictly increasing
   `a(λ)/a(w₀)`, with `a(w₀) > 0`. Every cut between successive ratios is
   realized by `λ − c w₀`. Apply factor separation with middle factor `1`
   at such cuts. `mem_of_ofFn_prod_mem_of_strictMono` then gives membership
   of each extended root factor. `mem_filtrationBlock` descends it to the
   full rational block, retaining the `2a` contribution at the same depth
   for multipliable `a`. Multiply in `H(x,r)` to finish.

`comap_characterMoyPrasadPlus_eq` passes to the union at depths `s > r`
using antitonicity and `mem_iSup_depth_gt` on both sides.
`map_characterMoyPrasad_eq` also identifies the image of `H(x,r)` with the
intersection of `U(x,r)` and the Galois fixed subgroup, using `mem_fixed_iff`.

The mathematical conventions and source details are in `KPCharacterMoyPrasad.md`.
The character condition and strict union come from Moy–Prasad, *Jacquet
functors and unrefined minimal K-types*, §§3.1–3.2, pp. 102–103. The
constant-depth blocks, centralizer intersection and unramified comparison
use Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach*, §7.2, Definition
7.3.3, Lemmas 8.5.19 and 9.8.1, Proposition 9.8.3 and §13.2, pp. 468–469,
with the §9.8 correction on p. 41 of the errata. No equality with the
minimal congruent filtration at positive depth is used.

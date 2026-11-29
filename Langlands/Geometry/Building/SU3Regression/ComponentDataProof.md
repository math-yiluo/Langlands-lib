# The quasi-split `SU_3`: proof of `SU3ComponentDataStatement`

Module `Langlands.Geometry.Building.SU3Regression.ComponentDataProof`.

The theorem `Langlands.Geometry.Building.su3ComponentData` proves exactly
`Langlands.Geometry.Building.SU3ComponentDataStatement.{u}` of
`Langlands.Geometry.Building.SU3Regression.ComponentData`, at an arbitrary universe `u`. The
statement's Markdown (`ComponentData.md`) records the sources (Kaletha–Prasad, *Bruhat–Tits
Theory: A New Approach*, 2023, Definition 2.6.23, §2.7 and §7.8, and the corrections of
1 November 2024) and the meaning of every object.

Fix `F`, `E`, `H`, `w`, `hw`, write `G = HermitianRoot.SchemeModel.groupScheme F E H w hw`, and let
`D : KPBuildingDatum G` satisfy `D.SatisfiesGroupAxioms`, with `P = D.base`. The only property of
`G` that the proof uses is that it is simply connected
(`HermitianRoot.SchemeModel.isSimplyConnected`); the argument works for every such datum `D`,
not only for a constructed one. Of the group axioms it uses the apartment axioms
(`hD.affineRootSystem.apartmentAxioms`), AS 6 (`hD.affineRootSystem.compatibleApartmentFacets`),
the normalizer clause of Axiom 4.1.1 (`hD.building.normalizerApartmentStabilizer`), the Tits
system of Axiom 4.1.9 (`hD.titsSystem`) and the clause `neutral_points` of Axiom 4.1.20
(`hD.bruhatTitsGroupSchemes.neutral_points`).

## `G(F)^0 = G(F)`

`P.zeroSubgroup` is `G(F)^♮ ⊔ Z(F)^0` for the zero datum `P.zeroDatum` (KP Definition
2.6.23(3)), where `G(F)^♮` is the image of `C(F) → G(F)` for the supplied simply connected
derived cover `π : C → D`, `d : D → G`. Since `G` is simply connected, the Library's
`Langlands.BruhatTits.IntegralModels.simplyConnectedImage_eq_top_of_isSimplyConnected` shows
that this image is all of `G(F)` (the composite `π ≫ d` is an isomorphism). As
`G(F)^♮ ≤ G(F)^0` (`ZeroSubgroupDatum.simplyConnectedImage_le_zeroSubgroup`),
`P.zeroSubgroup = ⊤`.

## `G(F)^1 = G(F)`

A simply connected group is semisimple (`IsSimplyConnected.isSemisimple`), so by the Library's
`rationalCharacters_subsingleton_of_isSemisimple` its only rational character is `0`. By
`Plancherel.mem_rationalCommonNormKernel`, `g ∈ Plancherel.rationalCommonNormKernel G` means that
the normalized absolute value of `χ(g)` is `1` for every rational character `χ`; for `χ = 0`,
`χ(g) = 1` (`rationalCharacterEval_zero`), whose absolute value is `1`.

## Parahorics are pointwise fixers and setwise stabilizers

Let `x` be a building facet. The clause `neutral_points` of Axiom 4.1.20, at the model index
`BuildingModelIndex.ofFacet x`, says
`D.parahoric x = P.pointwiseFixer x.val ⊓ P.zeroSubgroup`; with `P.zeroSubgroup = ⊤` this is
`P.pointwiseFixer x.val`.

The pointwise fixer is contained in the setwise stabilizer
`MulAction.stabilizer (rationalPoints G) x.val` directly. Conversely, take a chamber of the
apartment: the apartment axioms make the affine roots a locally finite reflection arrangement,
which has a regular point `p`
(`IsLocallyFiniteReflectionArrangement.exists_regularPoint_closure`), and Axiom 4.1.9
(`hD.titsSystem`) gives a building Tits system at the chamber of `p`. The Library's
`ParahoricBuildingData.facetZeroStabilizer_smul_eq` says that, under the apartment axioms, the
normalizer clause, AS 6 and such a Tits system, an element of `G(F)^0` preserving a building
facet fixes each of its points. Every `g ∈ G(F)` lies in `G(F)^0 = G(F)`, so an element
preserving `x.val` fixes it pointwise.

## No length-zero data

- `Z(F)^0` is normal in `N(F)`: this is the Library's
  `ParahoricBuildingData.normal_normalizerZero`, which holds for all parahoric building data.
- `P.affinePart = ⊤`: `P.affinePart` is the image in `W̃^0 = N(F)/Z(F)^0` of
  `N(F) ∩ G(F)^0 = P.normalizerZeroComponent`. Every `n ∈ N(F)` lies in `G(F)^0 = G(F)`, so every
  coset `n Z(F)^0` lies in the image.
- `P.chamberStabilizer C = ⊥` for every chamber `C` of the apartment: an element of
  `P.chamberStabilizer C` is the coset of some `n ∈ N(F)` with `n • C = C`. Since `n ∈ G(F)^0`,
  the Library's
  `ParahoricBuildingData.mem_normalizerZero_of_stabilizes_chamber_of_isSimplyConnected` (for a
  simply connected group under the apartment axioms, a chamber-preserving element of
  `N(F) ∩ G(F)^0` lies in `Z(F)^0`) gives `n ∈ Z(F)^0`, so its coset is trivial.

The proof establishes the conclusions as the statement gives them and claims nothing further;
in particular it does not identify `W̃^0` with the affine Weyl group of the affine roots.

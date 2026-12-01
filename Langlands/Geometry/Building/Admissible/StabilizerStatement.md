# Stabilizers and parahoric subgroups under admissible embeddings

This module states `Langlands.Geometry.Building.AdmissibleEmbeddingStabilizerStatement` for the
buildings of a valid KP building assignment. It states the result and does not prove it.

## Statement

Let `𝔅` be a KP building assignment with `𝔅.IsValid`, `F` a nonarchimedean local field and
`e : G ⟶ H` a closed immersion (`IsClosedSubgroup e`) of connected reductive groups over `F`, with
building data `B_G = 𝔅.buildingData F G hG`, `B_H = 𝔅.buildingData F H hH` and parahoric data
`P_G = (𝔅.datum F G hG).base`, `P_H = (𝔅.datum F H hH).base` (`ParahoricBuildingData`, whose
underlying building data are `B_G` and `B_H`). For every `e`-admissible map `θ : B̃(G) → B̃(H)`
(an admissible embedding) and every `z ∈ B̃(G)`:

1. `G(F)_z ⊆ e⁻¹(H(F)_{θ z})`, where `G(F)_z` and `H(F)_{θ z}` are the full stabilizers of points
   of the enlarged buildings (`enlargedStabilizer`);
2. if `Q_G` is a parahoric subgroup of `G(F)` at the reduced image `z.1` of `z`
   (`P_G.IsParahoricAt z.1 Q_G`) and `Q_H` one of `H(F)` at the reduced image of `θ z`
   (`P_H.IsParahoricAt (θ z).1 Q_H`), then `Q_G ⊆ e⁻¹(Q_H)`.

## Relation to the source and to the other statements

These are the inclusions `G(F)_z ⊆ H(F)_{ι(z)}` and `G(F)^0_z ⊆ H(F)^0_{ι(z)}` for an admissible
embedding `ι : B̃(G) → B̃(H)`. By KP Propositions 14.6.1 and 14.6.2(2) every admissible embedding
is the embedding `ϕ_{x̃,ỹ}` of an adapted pair, so the statement covers the embeddings of
`AdaptedEmbeddingStatement`; it is stated for every admissible embedding.

- Part 1 is a consequence of the `e`-equivariance in Definition 14.0.1: if `g · z = z` then
  `e(g) · θ(z) = θ(g · z) = θ(z)`. The full stabilizer of a point of the enlarged building is
  `G(F)^1 ∩ G(F)_x` at its reduced image `x` (KP Lemma 4.3.3; `enlargedStabilizer_eq_compactStabilizer`).
  Full stabilizers, `G(F)^1`-stabilizers and parahoric subgroups are different groups, and only
  the first appears in part 1.
- Part 2 concerns the parahoric subgroups `G(F)^0_x` of KP Definition 7.4.1. In the Library,
  `ParahoricBuildingData.parahoricAt x = P_x = Z(F)^0 · G(F)^♯_x` for points of the base apartment
  (with `Z(F)^0` and `G(F)^0` from the data of KP Definition 2.6.23), and `IsParahoricAt y Q` says
  that `Q = g P_x g⁻¹` for some `g` and `x` with `y = g · x`. A parahoric subgroup at `z ∈ B̃(G)`
  is the one at its reduced image, since `G(F)^0 ⊆ G(F)^1`. The inclusion follows from part 1
  together with `G(F)^0_x = G(F)^0 ∩ G(F)_x` and `e(G(F)^0) ⊆ H(F)^0`. The last inclusion is the
  functoriality of `G(F)^0`, which KP obtain from the Kottwitz homomorphism (Lemma 11.5.1; the
  Library's `reductiveKottwitzFunctoriality`). The Library defines `G(F)^0` by KP Definition
  2.6.23 rather than as a Kottwitz kernel, so a proof must compare the two descriptions.

No positive-depth Moy–Prasad filtration or integral-model compatibility is asserted.

## Sources

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`: Definition 14.0.1 (printed p.490), Propositions 14.6.1 and 14.6.2 (printed pp.502–504),
Lemma 4.3.3 (printed p.179), Definition 2.6.23, Definition 7.4.1, Lemma 11.5.1.
The authors' corrections of 1 November 2024, `kaletha-prasad-2024-corrections`, SHA-256
`23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`, list no change to
Chapter 14.

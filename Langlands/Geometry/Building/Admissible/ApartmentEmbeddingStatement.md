# Equivariant embeddings of an apartment into `B(M)` (KP Proposition 14.4.1)

This module states `Langlands.Geometry.Building.NormalizerApartmentEmbeddingStatement`, KP
Proposition 14.4.1(1), for the buildings of a valid KP building assignment and the maximal split
torus `S` of the building data of `G`. It states the result and does not prove it.

## The setting

The hypotheses describe the setting of KP §14.3 (first paragraph), which §§14.4–14.6 keep:

- `𝔅` is a KP building assignment with `𝔅.IsValid`; `F` is a nonarchimedean local field (any
  universe `u`, any characteristic);
- `e : G ⟶ H` is a closed immersion (`IsClosedSubgroup e`) of connected reductive groups;
- `a_G : A ⟶ G` is the split component `A_G` of `G`, the maximal split central torus
  (`IsSplitComponent a_G`);
- `m : M ⟶ H` represents the centralizer `Z_H(A_G)` of the torus `a_G ≫ e`
  (`(torusCentralizer (a_G ≫ e)).IsRepresentedBy m`: a monomorphism whose points are the points
  of the centralizer), and `M` is connected reductive (`hM`); KP: "`M = Z_H(A_G)` is a Levi
  subgroup of `H` that contains `G`". The hypothesis `hM` is needed to form the assignment's
  data for `M`; it is a property of `M` that the source establishes, not an extra assumption;
- `e_M : G ⟶ M` satisfies `e_M ≫ m = e`; it is the inclusion `G ⊆ M`.

The building data are `B_G = 𝔅.buildingData F G hG`, `B_H = 𝔅.buildingData F H hH` and
`B_M = 𝔅.buildingData F M hM`, and `e_M* = centralFactorMap e_M : V(A_G) → V(A_M)` is the map
induced by the inclusion `A_G ⊆ A_M` in the coordinates `CentralFactor G = Hom(X^*_F(G), ℝ)`
(see `Langlands.Geometry.Building.Admissible.Maps`).

## Statement

Let `S` be the maximal split torus of `B_G` (`B_G.i : S ⟶ G`) and `A(S)` its apartment.

1. (Existence.) Let `h ∈ M(F)`, `φ : S ⟶ S_M` and `y₀ ∈ A(S_M)` with
   `IsChartTorusMap B_G B_M e_M 1 h φ` (the torus `S` maps into `h S_M h⁻¹` through `φ`), so that
   `y = h · y₀` lies in `B(M)_S`. Suppose that for every `n ∈ N_G(S)(F)` there is `u ∈ V(S)` with
   `e_M(n) · y = y + u` (`chartTranslate`), that is, the `V(S)`-orbit of `y` is
   `N_G(S)(F)`-stable. Then there is a map `Φ : A(S) → B(M)` with
   `IsNormalizerApartmentEmbedding B_G B_M e_M Φ` whose image contains `y`.
2. (Uniqueness.) Two maps `Φ, Φ' : A(S) → B(M)` with `IsNormalizerApartmentEmbedding` whose
   images meet are equal.

`IsNormalizerApartmentEmbedding` (from `Langlands.Geometry.Building.Admissible.Adapted`) says
that `Φ` maps `A(S)` into an apartment `h · A(S_M)` of `M` whose torus contains `S`, affinely
with linear part induced by `S → h S_M h⁻¹`, that `Φ` is `N_G(S)(F)`-equivariant, and that `Φ` is
injective.

## Relation to the source

KP Proposition 14.4.1 (printed p.498): "(1) The map that sends a `V(S/A_G) ⋊ N_G(S)(k)`-equivariant
embedding `ϕ : A(S, G) → B(M)_S` to its image is a bijection between the set of such embeddings
and the set `[B(M)_S / V(S/A_G)]^{N_G(S)(k)}`. (2) Given `ȳ` in that set, let `ϕ_{S,ȳ}` denote the
corresponding embedding. The assignment `(S, ȳ) ↦ ϕ_{S,ȳ}` is `G(k)`-equivariant."

- The image of an equivariant embedding is a single `V(S)`-orbit stable under `N_G(S)(k)`; this
  follows directly from the definition of `IsNormalizerApartmentEmbedding` and is not restated.
- Surjectivity of the bijection is part 1: every `N_G(S)(k)`-fixed orbit `ȳ`, represented by a
  point `y = h · y₀` of an apartment of `M` containing `S`, is the image of an embedding. The
  hypothesis on `y` is the condition `ȳ ∈ [B(M)_S / V(S/A_G)]^{N_G(S)(k)}`: `V(S)` acts on
  `B(M)_S` through `V(S/A_G)`, since the image of `V(A_G)` lies in `V(A_M)`, which acts trivially
  on the apartments of `M`; and the action of `V(S)` on `B(M)_S` restricts on each apartment
  containing `S` to the apartment's translation action (KP Proposition 9.7.2(1)), so the orbit
  can be computed in the chart `h`.
- Injectivity of the bijection is part 2: embeddings with the same image are equal; since images
  are orbits, it suffices that the images meet.
- Part (2) of the source, the `G(k)`-equivariance of `(S, ȳ) ↦ ϕ_{S,ȳ}`, is how the embeddings
  for the other maximal split tori `g S g⁻¹` are obtained from those for `S`: the embedding for
  `g S g⁻¹` and `g · ȳ` is `g ∘ ϕ_{S,ȳ} ∘ g⁻¹`. The Library's apartments are the charts
  `g · A(S)`, so the statement is made for the base torus `S` and the other tori are reached by
  this transport; it is not stated separately.

## Sources

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`: §14.4 and Proposition 14.4.1 with its proof (printed pp.497–499 / PDF pp.528–530),
Proposition 9.7.2 (printed p.369 / PDF p.400).
The authors' corrections of 1 November 2024, `kaletha-prasad-2024-corrections`, SHA-256
`23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`, list no change to
Chapter 14 or §9.7.

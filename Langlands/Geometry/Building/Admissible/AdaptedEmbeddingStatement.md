# Admissible embeddings from adapted pairs (KP Proposition 14.6.1)

This module states `Langlands.Geometry.Building.AdaptedEmbeddingStatement`, KP Proposition
14.6.1, for the buildings of a valid KP building assignment. It states the result and does not
prove it.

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

Let `(x̃, ỹ) ∈ B̃(G) × B̃(H)` be an adapted pair, `IsAdaptedPair B_G B_H e a_G x̃ ỹ` (KP
Definition 14.5.1 with Remark 14.5.2, from `Langlands.Geometry.Building.Admissible.Adapted`).

1. There is a unique `e`-admissible map `θ : B̃(G) → B̃(H)` with `θ x̃ = ỹ`.
2. Let `θ` be such a map, and let `x̃ = g · x₀` be a chart of `x̃` (the enlarged apartment
   `g · Ã(S)` of the maximal split torus `g S g⁻¹` contains `x̃`).
   - (Enlarged form.) For every chart `ỹ = h · y₀` of an enlarged apartment of `H` whose torus
     contains `e(g S g⁻¹)` through `φ` (`IsChartTorusMap B_G B_H e g h φ`), and every `v ∈ V(S)`,
     `θ(g · (v + x₀)) = ỹ + v`, where `ỹ + v = enlargedChartTranslate B_H h φ y₀ v`.
   - (Reduced form.) Let `ϕ : B(G) → B(M)` (`e_M`-admissible) and `ψ : B̃(M) → B̃(H)`
     (`m`-admissible) satisfy `θ(x, c) = ψ(ϕ x, e_M* c)`, so that `(ϕ, ψ)` is the pair attached to
     `θ` by KP Proposition 14.3.1, and let `y_M ∈ B(M)` and `c` satisfy `ψ(y_M, c) = ỹ`. Then for
     every chart `x = g · x₀` of the reduced image `x` of `x̃` (`x₀ ∈ A(S)`), the map
     `z ↦ e_M(g)⁻¹ · ϕ(g · z)` satisfies `IsNormalizerApartmentEmbedding B_G B_M e_M`, and
     `ϕ(g · x₀) = y_M`.

## Relation to the source

KP Proposition 14.6.1 (printed p.502): "Let `(x̃, ỹ)` be a pair of adapted points in
`B̃(G) × B̃(H)`. There exists a unique admissible embedding `ϕ_{x̃,ỹ} : B̃(G) → B̃(H)` mapping `x̃`
to `ỹ`. If `(ϕ, ψ)` is the corresponding pair as in Proposition 14.3.1, the restriction of `ϕ`
to any apartment `A(S, G)` equals the map `ϕ_{S,ȳ}`."

Part 1 is the first sentence: uniqueness is relative to the adapted pair, and no canonical
embedding is asserted (admissible embeddings are not unique; KP Lemma 14.0.5, Proposition
14.6.2).

Part 2 is the second sentence, with the orbit `ȳ` specified from the adapted data. In
Definition 14.5.1 the orbit `ȳ ∈ B(M)_S / V(S/A_G)` is the orbit of `y_M`, the image of `ỹ` under
the projection `B(H)_{A_G} = B(H)_{A_M} → B(M)` of §9.7; so the apartments in question are those
`A(S, G)` containing `x`, for which adaptedness gives `y_M ∈ B(M)_S`. The map `ϕ_{S,ȳ}` is the
`V(S) ⋊ N_G(S)(k)`-equivariant embedding of `A(S, G)` into `B(M)_S` with image the orbit `ȳ`
(Proposition 14.4.1(1)); it maps `x` to `y_M` by condition (2) of Definition 14.5.1.

- The reduced form states exactly this, for each chart `x = g · x₀` with `x₀ ∈ A(S)`, so that the
  apartment through `x` is the apartment `g · A(S)` of `S_g = g S g⁻¹`. On that apartment the
  orbit is `[y_M]`, and the Lean equation `ϕ(g · x₀) = y_M` anchors the restriction of `ϕ` to
  `g · A(S)` at `y_M`. The statement reads the restriction in the chart `g`: the normalized map
  `ζ_g : z ↦ e_M(g)⁻¹ · ϕ(g · z)` on the base apartment `A(S)` is a
  `V(S) ⋊ N_G(S)(F)`-equivariant embedding with `ζ_g(x₀) = e_M(g)⁻¹ · y_M`. By Proposition
  14.4.1(2), which transports both the torus and the orbit, `ζ_g` is `ϕ_{S, [e_M(g)⁻¹ · y_M]}`
  exactly when the restriction of `ϕ` to `g · A(S)` is `ϕ_{S_g, [y_M]}`. An equivariant embedding
  is determined by one point of its image (Proposition 14.4.1(1)), so this is the equality with
  `ϕ_{S_g,ȳ}`, `ȳ = [y_M]`. The point `y_M` enters through the equation `ψ(y_M, c) = ỹ`. In the
  decomposition of §9.7.5 an admissible embedding `ψ : B̃(M) = B(M) × V(A_M) → B̃(H)` satisfies
  `π ∘ ψ = pr₁`, where `π : B̃(H)_{A_M} → B(M)` is the projection of §9.7 and `pr₁` the first
  projection. So for each fixed `c` the map `m ↦ ψ(m, c)` is a section of `π`, and `ψ(m, c) = ỹ`
  forces `m = π(ỹ) = y_M`. KP use this in the uniqueness part of the proof of Proposition 14.6.1,
  where it gives `ϕ₁(x) = y_M` and `ψ₁(y_M) = ỹ` after normalizing `x̃ = (x, 0)`.
- The enlarged form states the same identification without the auxiliary pair `(ϕ, ψ)`: the
  restriction of `θ` to the enlarged apartment `g · Ã(S)` through `x̃` is the map
  `x̃ + v ↦ ỹ + v`, which by condition (2) of Definition 14.5.1 (as rendered in `IsAdaptedChart`)
  is `N_G(S_g)(F)`-equivariant and projects to `ϕ_{S_g,[y_M]}` in `B(M)`. The translate `ỹ + v` is computed in any apartment of `H`
  containing `ỹ` and the torus; by KP Proposition 9.7.2(1) it does not depend on that
  apartment.

## Sources

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`: Proposition 14.6.1 and its proof (printed pp.502–503 / PDF pp.533–534), Definition 14.5.1
and Remark 14.5.2 (printed p.500), Propositions 14.3.1 and 14.4.1 (printed pp.496–499), §9.7.5
(printed pp.371–372).
The authors' corrections of 1 November 2024, `kaletha-prasad-2024-corrections`, SHA-256
`23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`, list no change to
Chapter 14.

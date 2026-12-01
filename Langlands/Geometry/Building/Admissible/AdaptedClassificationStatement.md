# Comparison of admissible embeddings through adapted pairs (KP Proposition 14.6.2)

This module states `Langlands.Geometry.Building.AdaptedEmbeddingComparisonStatement`, KP
Proposition 14.6.2, for the buildings of a valid KP building assignment. It states the result and
does not prove it.

## The setting

`𝔅` is a KP building assignment with `𝔅.IsValid`, `F` a nonarchimedean local field,
`e : G ⟶ H` a closed immersion (`IsClosedSubgroup e`) of connected reductive groups over `F`,
and `a_G : A ⟶ G` the split component of `G` (`IsSplitComponent a_G`), with building data
`B_G = 𝔅.buildingData F G hG` and `B_H = 𝔅.buildingData F H hH`. Adapted pairs are
`IsAdaptedPair B_G B_H e a_G` (KP Definition 14.5.1 with Remark 14.5.2).

## Statement

1. Let `(x̃₁, ỹ₁)` and `(x̃₂, ỹ₂)` be adapted pairs and `θ₁`, `θ₂` `e`-admissible maps
   `B̃(G) → B̃(H)` with `θ₁ x̃₁ = ỹ₁` and `θ₂ x̃₂ = ỹ₂` (by KP Proposition 14.6.1 these are the
   embeddings `ϕ_{x̃₁,ỹ₁}` and `ϕ_{x̃₂,ỹ₂}`). Take any chart of a common enlarged apartment of `x̃₁`
   and `x̃₂`: `g ∈ G(F)`, `x₀` and `v ∈ V(S)` with `x̃₁ = g · x₀` and `x̃₂ = g · (v + x₀)`; and any
   chart `ỹ₁ = h · y₀` of an enlarged apartment of `H` whose torus contains `e(g S g⁻¹)` through
   `φ` (`IsChartTorusMap B_G B_H e g h φ`). Then `θ₁ = θ₂` if and only if `ỹ₂ = ỹ₁ + v`, where
   `ỹ₁ + v = enlargedChartTranslate B_H h φ y₀ v`.
2. If `θ : B̃(G) → B̃(H)` is `e`-admissible, then `(x̃, θ x̃)` is an adapted pair for every
   `x̃ ∈ B̃(G)`.

## Relation to the source

KP Proposition 14.6.2 (printed p.503): "(1) Let `(x̃₁, ỹ₁)` and `(x̃₂, ỹ₂)` be two pairs of
adapted points. Then `ϕ_{x̃₁,ỹ₁} = ϕ_{x̃₂,ỹ₂}` if and only if for one, hence any, maximal `k`-split
torus `S ⊂ G` such that `x̃₁, x̃₂ ∈ Ã(S, G)`, the points `ỹ₁, ỹ₂ ∈ B(H)_S` are in the same
`V(S)`-orbit and elements `x̃₂ − x̃₁` and `ỹ₂ − ỹ₁` of `V(S)` are equal. (2) Let
`ϕ̃ : B̃(G) → B̃(H)` be an admissible embedding. Then `(x̃, ϕ̃(x̃))` is a pair of adapted points for
any `x̃ ∈ B̃(G)`."

In part 1 the torus `S` of the source is `g S g⁻¹`, the difference `x̃₂ − x̃₁` is `v`, and "`ỹ₂`
is in the `V(S)`-orbit of `ỹ₁` with `ỹ₂ − ỹ₁ = v`" is `ỹ₂ = ỹ₁ + v`. The translate `ỹ₁ + v` is
computed in a chart `h` of an apartment of `H` containing `ỹ₁` and the torus; by KP Proposition
9.7.2(1) the action of `V(S)` on `B̃(H)_S` restricts to the translation action of each such
apartment, so the result does not depend on the chart. The statement quantifies over all charts
of `x̃₁, x̃₂` and of `ỹ₁`, which is the source's "any" (such charts exist: two points of `B̃(G)` lie
in a common apartment, and the adapted pair provides a chart for `ỹ₁`). The source states part
(1) for the embeddings `ϕ_{x̃ᵢ,ỹᵢ}` of Proposition 14.6.1; the statement takes any admissible
`θᵢ` with `θᵢ x̃ᵢ = ỹᵢ`, which by the uniqueness in Proposition 14.6.1 are those embeddings.

Part 2 is the source's part (2).

## Sources

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`: Proposition 14.6.2 and its proof (printed pp.503–504 / PDF pp.534–535), Proposition 14.6.1
(printed p.502), Definition 14.5.1 and Remark 14.5.2 (printed p.500), Proposition 9.7.2 (printed
p.369).
The authors' corrections of 1 November 2024, `kaletha-prasad-2024-corrections`, SHA-256
`23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`, list no change to
Chapter 14.

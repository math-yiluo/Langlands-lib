# Composites of admissible maps (KP Fact 14.0.2)

This module states `Langlands.Geometry.Building.AdmissibleCompositionStatement`, KP Fact 14.0.2.
It states the result and does not prove it.

## Statement

For a nonarchimedean local field `F`, affine group schemes `G₁`, `G₂`, `G₃` over `F` with
arbitrary supplied building data `B₁`, `B₂`, `B₃` (`ValuationBuildingData`) and homomorphisms
`f₁ : G₁ ⟶ G₂`, `f₂ : G₂ ⟶ G₃`:

- if `Φ₁ : B̃(G₁) → B̃(G₂)` is `f₁`-admissible and `Φ₂ : B̃(G₂) → B̃(G₃)` is `f₂`-admissible
  (`IsAdmissibleEnlargedMap`), then `Φ₂ ∘ Φ₁` is `f₁ ≫ f₂`-admissible;
- the same for maps of reduced buildings (`IsAdmissibleMap`).

## Relation to the source

KP Fact 14.0.2 (printed p.490): "If `f₁ : G₁ → G₂` and `f₂ : G₂ → G₃` are two homomorphisms
between connected reductive `k`-groups, `ϕ₁ : B̃(G₁) → B̃(G₂)` is `f₁`-admissible, and
`ϕ₂ : B̃(G₂) → B̃(G₃)` is `f₂`-admissible, then `ϕ₂ ∘ ϕ₁` is `f₂ ∘ f₁`-admissible. The same
holds for maps between the reduced buildings." The source records it as a fact without proof.

The statement is made for arbitrary supplied building data, not only those of an assignment,
because it follows from Definition 14.0.1 alone: equivariance composes, and for a chart `g` of
`G₁` the chart `h` of `G₂` provided by `Φ₁` and the chart `h'` of `G₃` provided by `Φ₂` for
`h` satisfy `IsChartTorusMap B₁ B₃ (f₁ ≫ f₂) g h' (φ₁ ≫ φ₂)`; the composite of the two chart maps
is equivariant for `V(S₁) → V(S₂) → V(S₃)`, which is the real cocharacter map of `φ₁ ≫ φ₂` by
functoriality of real cocharacter maps (used in the Library as `cocharacterMapReal_comp`). Connected reductivity is part of each
`ValuationBuildingData`.

## Sources

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`: Definition 14.0.1 and Fact 14.0.2 (printed p.490 / PDF p.521).
The authors' corrections of 1 November 2024, `kaletha-prasad-2024-corrections`, SHA-256
`23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`, list no change to
Chapter 14.

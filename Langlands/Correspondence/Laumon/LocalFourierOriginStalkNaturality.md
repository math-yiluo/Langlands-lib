# Naturality of the map of stalks at the origin

Module `Langlands.Correspondence.Laumon.LocalFourierOriginStalkNaturality`. It imports
`LocalFourierOriginStalkMap`, `LocalFourierOriginNaturalityLemmas` and
`Langlands.Tactic.OpaqueExpand`.

## Results

- `stalkMap_naturality_pointwise` is an abstract lemma about categories and functors. Take
  functors `Lx : 𝒳 ⥤ 𝒱`, `Lsp : 𝒳 ⥤ 𝒮` and `Lpt : 𝒮 ⥤ 𝒱` with an isomorphism
  `e : Lx ≅ Lsp ⋙ Lpt`, further functors `P₁, P₂`, and functors `Hm1, H1` with an isomorphism
  `sI : [2] ⋙ Hm1 ≅ H1`. Let `M : X₁ ⟶ X₂` and `N : Z₁ ⟶ Z₂` be morphisms and
  `Θᵢ : Lsp(Xᵢ) ⟶ Zᵢ[2]` maps with `Lpt(Lsp(M) ≫ Θ₂) = Lpt(Θ₁ ≫ N[2])`. Let
  `pᵢ : P₂P₁Lpt(Zᵢ[2]) ⟶ (P₂P₁Lpt(Zᵢ))[2]` be maps that commute with `N`. Then the composite
  `Hm1(P₂P₁(eᵢ ≫ Lpt(Θᵢ)) ≫ pᵢ) ≫ sI` intertwines `Hm1(P₂P₁Lx(M))` with `H1(P₂P₁Lpt(N))`.
- `localFourierOriginStalkMapOf_naturality` is the case of the stalks at the origin of the chart
  at `∞'`. Let `M` be a map of global vanishing cycles
  `localFourierGlobalVanishingCycles ℓ ψ .zeroInfinity K₁ ⟶ … K₂`. Let `N` be a map of local
  vanishing cycles `localFourierVanishingCycles ℓ ψ .zeroInfinity (localFourierInput ℓ V₁) ⟶ …`.
  Let `Θ₁, Θ₂` be morphisms as in `localFourierOriginStalkMapOf` such that, after pullback to the
  closed point `localFourierStrictPoint k`, `sp^*(M) ≫ Θ₂ = Θ₁ ≫ N[2]` (hypothesis `hΘ`). Then

  ```
  H⁻¹(stalk of M at (0, ∞')) ≫ localFourierOriginStalkMapOf ℓ ψ K₂ V₂ Θ₂
    = localFourierOriginStalkMapOf ℓ ψ K₁ V₁ Θ₁ ≫ H¹(stalk of N).
  ```

  Only the pullback of the square to the point is assumed, not the square itself.

## Proofs

The abstract lemma pastes three squares. The first is the naturality of `e` with the hypothesis on
`Θᵢ`. The second is the image of that square under `P₂ ∘ P₁` followed by the hypothesis on `pᵢ`.
The third is the naturality of `sI`.

The concrete theorem applies the abstract lemma. `Lx` and `Lpt` are the derived pullbacks to the
strict points, `Lsp` is the pullback along the strict special chart map, and `e` is
`leftDerivedUpperStarCompOfEq`. `P₁` and `P₂` are the direct image to `Spec ℤ` and the derived
coefficient sections, `sI` is the degree shift of `homologyFunctor`, and `pᵢ` are the stalk shift
isomorphisms. Their naturality is `pointStalkShiftIso_naturality`, from
`LocalFourierOriginNaturalityLemmas`. The concrete hypotheses and the final identification are
passed through `opaque_cast` (module `Langlands.Tactic.OpaqueExpand`), so that the kernel checks
the definitional unfoldings. Two local high-priority instances, for the additivity of
`condensedRingCoefficientSections` and for K-injective resolutions over `Spec ℤ`, shorten instance
search.

# Lemmas for the naturality of the comparisons at the closed pair

Module `Langlands.Correspondence.Laumon.LocalFourierOriginNaturalityLemmas`. It imports
`LocalFourierComparison` and `LocalFourierStalkCanonicity`.

The local Fourier comparison maps of `LocalFourierComparison` (the strict kernel identification
`localFourierStrictKernelIso`, the chart comparison `localFourierChartComparison` and the maps of
stalks built from them) are composites of several natural maps. This module collects the
diagram lemmas used to show that these composites are natural in the input complex. Except for
the last two, they are stated for arbitrary categories and functors, so that the concrete
naturality statements reduce to one application each.

## Results

| Declaration | Content |
| --- | --- |
| `comp₄_naturality` | pasting four commutative squares `vᵢ ≫ bᵢ₊₁ = aᵢ₊₁ ≫ vᵢ₊₁` gives `v₀ ≫ b₁ ≫ b₂ ≫ b₃ ≫ b₄ = (a₁ ≫ a₂ ≫ a₃ ≫ a₄) ≫ v₄` |
| `comp₃_commShiftIso_naturality` | for functors `F₁, F₂, F₃` commuting with the shift by `ℤ`, the composite shift isomorphism `F₃(F₂((F₁.commShiftIso n).app Y)) ≫ F₃((F₂.commShiftIso n).app _) ≫ (F₃.commShiftIso n).app _` is natural in `Y` |
| `kernelIdentification_square` | for a natural transformation `bc : GK ⟶ R ⋙ sm ⋙ LK ⋙ s2` and maps `d₁, d₂` with `sm(R(g)) ≫ d₂ = d₁ ≫ y`, the maps `P(bc_{Kᵢ} ≫ s2(LK(dᵢ)))` intertwine `P(GK(g))` and `P(s2(LK(y)))` |
| `stalkMap_naturality_aux` | the maps `Hm1(pc(e_X ≫ Lpt(Θ))) ≫ Hm1(p) ≫ sI` of degree `-1` cohomology built from a natural isomorphism `e : Lx ≅ Lsp ⋙ Lpt`, a map `Θ : Lsp(X) ⟶ Z[2]`, a map `p` and a natural isomorphism `sI : [2] ⋙ Hm1 ≅ H1` are natural, provided `Θ` and `p` are |
| `triangleHom₃_comp_eq` | in a pretriangulated category, let `T₀` be a distinguished triangle with zero first vertex; for two composites of morphisms of triangles out of `T₀`, `A ≫ t₂ ≫ β₂ ≫ τ₂` and `t₁ ≫ β₁ ≫ τ₁ ≫ Γ`, whose second components agree through three commutative squares, the third components agree |
| `chartNearbyShiftIso_naturality` | the shift isomorphism `chartNearbyShiftIso Λ f K n` of the nearby cycles of a strict chart is natural in `K` |
| `pointStalkShiftIso_naturality` | the shift isomorphism `pointStalkShiftIso Λ f C x n` of the stalk complexes at a point `x` of the special fibre is natural in `C` |

## Proofs

The square lemmas are proved by rewriting with the given squares, `Category.assoc` and
`Functor.map_comp`. In `triangleHom₃_comp_eq` the second morphism of `T₀` is an isomorphism
because its first vertex is zero (`Triangle.isZero₁_iff_isIso₂`). The two composites of morphisms of
triangles then have equal second components, so by `map_triangleHom₃_eq_of_isIso` (module
`LocalFourierStalkCanonicity`, applied to the identity functor) they have equal third components.
The two shift lemmas unfold the shift isomorphisms. `chartNearbyShiftIso` is the composite of the
shift isomorphisms of `Lε^*`, `Rj_*` and `Li^*`, and `pointStalkShiftIso` that of `Lx^*`,
`R(toSpecZ)_*` and the derived coefficient sections. Both then follow from
`comp₃_commShiftIso_naturality`.

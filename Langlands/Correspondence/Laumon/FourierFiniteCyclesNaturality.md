# Naturality of the finite Fourier stalk restriction

Module `Langlands.Correspondence.Laumon.FourierFiniteCyclesNaturality`, namespace
`Langlands.Henniart.Laumon`. It imports `FourierFiniteCyclesFactorization` and
`PointStalkRestriction` (both in `Langlands.Correspondence.Laumon`) and the tactic module
`Langlands.Tactic.KernelApplication`.

## Notation

As in `FourierFiniteCyclesFactorization`: `Λ = Profinite.padicAlgClRingObj ℓ`, `p : D × A' → A'`
the proper projection, `S_a` the trait at `a : κ`, `π` the arithmetic finite chart, `f₀` the
identity chart of `S_a`, `ι = endStrictRingHom κ`. `g : K ⟶ K'` is a morphism of bounded
constructible complexes on the source line. `finiteFourierShiftedKernelMap`,
`finiteFourierChartKernelMap` and `finiteFourierTargetComplexMap` are the maps it induces on
`B_K[1]`, on the chart kernels and on the restrictions of the transforms to `S_a`.

## Statements

Formal lemmas in arbitrary categories:

- `iso_trans_mapIso_comp_naturality`. For a functor `S`, isomorphisms `α : a ≅ S b`,
  `γ : b ≅ c` (and primed versions) and maps `δ : S c ⟶ d`, `δ'`, commuting squares for `α`, `γ`
  and `δ` give a commuting square for the composite `(α ≪≫ S.mapIso γ).hom ≫ δ`.
- `map_comp_naturality`. For a functor `F`, commuting squares for `m` and for `β` give a
  commuting square for `F.map m ≫ β`.
- `map_comp_naturality_of_eq`. The same for maps `t`, `t'` given by equations
  `t = F.map m ≫ β` and `t' = F.map m' ≫ β'`.
- `comp_eq_comp_of_map_comp`. From an equation `P = Q`, factorizations `P = a ≫ b`,
  `Q = c ≫ d` and a square `d ≫ t' = t ≫ r`, the square `(c ≫ t) ≫ r = a ≫ b ≫ t'`.

Schemes, any commutative condensed coefficient ring `Λ`:

- `pointRestriction_naturality`. Let `x₁ : P ⟶ Y₁` and `c : Y₁ ⟶ Y₂` with `x₁ ≫ c = x₂`. For maps
  `m : C₂ ⟶ Rc_* C₁` and `m' : C₂' ⟶ Rc_* C₁'`, and `α : C₁ ⟶ C₁'`, `β : C₂ ⟶ C₂'` with
  `m ≫ Rc_* α = β ≫ m'`, the restriction `L(x₂)^* C₂ ⟶ L(x₁)^* C₁` built from `m`, the pullback
  compositor of `x₁ ≫ c = x₂` and the counit of `Lc^* ⊣ Rc_*` is natural: followed by `L(x₁)^* α`
  it equals `L(x₂)^* β` followed by the restriction built from `m'`.

The finite Fourier comparisons:

- `finiteFourierPushforwardHom_naturality`. `finiteFourierPushforwardHom ℓ ψ` is natural in `K`:
  the transform of `g` followed by the realization at `K'` equals the realization at `K`
  followed by `Rp_*` of the map of shifted kernels.
- `finiteFourierArithmeticComparison_naturality`. `finiteFourierArithmeticComparison ℓ ψ a` is
  natural in `K`, with `Rπ_*` of the map of chart kernels on the target side.
- `finiteFourierTargetComparison_naturality`. `finiteFourierTargetComparison ℓ ψ a` is natural in
  `K`. On the source side the map is the strict pullback of the map of transforms. On the target
  side it is `Rc_*` of the strict pullback of the map of chart kernels.
- `finiteFourierStalkRestriction_naturality`. Let `T` be a system and `t` a natural proper
  exchange for `S`, `T` (`IsNaturalVanishingCyclesProperExchange`). Then
  `finiteFourierStalkRestriction` built from `t` is natural in `K`. This is clause 5 of
  `IsFiniteFourierStalkComparison`.

## Proofs

The formal lemmas follow by rewriting with `Functor.map_comp` and the hypotheses.
`pointRestriction_naturality` is `pullback_counit_naturality` (module `PointStalkRestriction`)
for the adjunction `derivedUpperStarLowerStarAdjunction Λ c` and the compositor
`leftDerivedUpperStarCompOfEq Λ hc`.

In the remaining proofs, the final application of a formal lemma is checked by the tactic
`exact_opaque_unfolding` (module `Langlands.Tactic.OpaqueElaboration`). It unfolds the listed
definitions of the finite Fourier construction and holds the derived functors opaque, so that
the comparison of the two sides does not unfold the derived functors.

`finiteFourierPushforwardHom_naturality`. `iso_trans_mapIso_comp_naturality` with the
naturality of the three components: the shift commutation of the inclusion of bounded
constructible complexes, the compatibility `boundedConstructibleLowerStarOfIsProperCompatibility`
and the shift commutation of `Rp_*`.

`finiteFourierArithmeticComparison_naturality`. `map_comp_naturality` with the previous
statement and the naturality of the base change map of the Cartesian square of the arithmetic
chart.

`finiteFourierTargetComparison_naturality`. `map_comp_naturality_of_eq` with the factorizations
`finiteFourierTargetComparison_eq_chartKernel` at `K` and `K'` (module
`FourierFiniteCyclesFactorization`), the previous statement and the naturality of the base change
map of `strictChartProjectionSquare`.

`finiteFourierStalkRestriction_naturality`. Apply `T.map` to the previous statement and expand
both sides with the composition law of `T.IsFunctorial`; with the second law of
`IsNaturalVanishingCyclesProperExchange` (naturality of `t`), `comp_eq_comp_of_map_comp` gives
the square
`(T.map comp_K ≫ t_K) ≫ R(c_s)_* (S.map …) = T.map (…) ≫ T.map comp_{K'} ≫ t_{K'}` in the
special-fibre direct image. `pointRestriction_naturality` transports it through the restriction
to the points and the counit of the special-fibre map. Its hypothesis is taken with the domain
as it stands (`note_dom`, module `Langlands.Tactic.KernelApplication`) and its conclusion is
converted to the goal by `exact_conv`, an implication checked by the kernel.

# Naturality of the chart comparison at the closed pair

Module `Langlands.Correspondence.Laumon.LocalFourierChartComparisonNaturality`. It imports
`LocalFourierStrictKernelNaturality` and `LocalFourierConcentrationPhases`.

## Setting

Fix a finite field `k`, a prime `ℓ ≠ char k`, an additive character `ψ` and a phase
`φ : LocalFourierPhase`. The module `LocalFourierComparison` defines the chart comparison

`localFourierChartComparison ℓ ψ φ T bc K d t θ = t.hom₃ ≫ T.1.map Λ (localFourierStrictKernelIso ℓ ψ φ bc K d) ≫ θ`.

It maps the global vanishing cycles of the shifted kernel of `K`, pulled back to the strict local
special fibre along `sp` (`strictChartSpecialMap` of `localFourierGlobalChartMap k φ`), to the
local vanishing cycles `Φ(TK(Y))[2]`. Here `t` is an exchange of vanishing-cycles triangles,
`T` a local system, `bc` a kernel identification, `d : SR(K)[-1] ⟶ Y` a map of shifted source
restrictions and `θ` a shift comparison of the local vanishing cycles. `SR` is
`localFourierSourceRestriction ℓ φ`, `TK` is `localFourierTraitKernel ℓ ψ φ` and `GK` is
`localFourierGlobalKernelFunctor ℓ ψ φ`. `x` is the closed pair `localFourierStrictPoint k` of the
local chart.

## Main result

`localFourierChartComparison_naturality ℓ ψ φ S₀ hS₀ T bc g y d d' hd t t' ht ht' θ θ' hθ hθ'`
holds for every phase `φ`. Let `S₀` be a system of vanishing-cycles maps on the global chart of
`φ` with `S₀.IsFunctorial`, `T` a local system and `bc` a kernel identification. Let
`g : K ⟶ K'` and `y : Y ⟶ Y'` satisfy `SR(g)[-1] ≫ d' = d ≫ y`. Let `t`, `t'` be weakly étale
exchanges (`IsLocalFourierChartExchange`) and `θ`, `θ'` shift comparisons with
`IsChartVanishingShift … 2`. Then

```
L(x)^*( L(sp)^*(S₀.map Λ (L(pg)^*(GK(g)))) ≫ localFourierChartComparison ℓ ψ φ T bc K' d' t' θ' )
  = L(x)^*( localFourierChartComparison ℓ ψ φ T bc K d t θ ≫ (T.1.map Λ (L(pl)^*(TK(y))))[2] ),
```

where `pg` and `pl` are the strict chart projections of the global and the local chart. The
square is stated after pullback to `x`. There the special fibre of the global kernel vanishes, by
`isZero_localFourierGlobalKernel_specialStalk` (module `LocalFourierConcentrationPhases`). So the
third component of a morphism out of the pulled-back global triangle is determined by its second
component.

## Abstract lemmas

- `map_comp_eq_of_comp_eq`: the image of a commutative square under a functor commutes.
- `natTrans_naturality_comp`: the naturality square of `α : F₁ ⋙ F₂ ⟶ G₁ ⋙ G₂`, with its objects
  written as iterated images `F₂.obj (F₁.obj X)`.
- `map_triangleHom₃_comp_eq_of_isZero`: let `G` be a triangulated functor and `T₀` a
  distinguished triangle with `G.obj T₀.obj₁` zero. Take two composites `A ≫ t₂ ≫ β₂ ≫ τ₂` and
  `t₁ ≫ β₁ ≫ τ₁ ≫ Γ` of four morphisms of triangles out of `T₀`. Suppose their second components
  agree through three commutative squares. Then their third components have the same image under
  `G`. The reason is that `G` maps the second morphism of `T₀` to an isomorphism, so the Library
  lemma `map_triangleHom₃_eq_of_isIso` (module `LocalFourierStalkCanonicity`) applies. The
  components are given by equations, so the lemma can be applied to morphisms of triangles that
  are known only through their components.
- `map_mapTriangle_hom₃_comp_eq_of_isZero`: the same when the source triangles are images under a
  triangulated functor `F`, the last morphism is the shift by `n` of a morphism of triangles `γ`,
  and the components of the first and the last morphism are given.

## Proof of the main result

- `isLocalFourierChartExchange_hom₂`: the second component of a weakly étale exchange is the
  pullback exchange `pullbackExchange` of nearby cycles of the morphism of strict chart models
  `traitNearbyModelMap`. This is the second clause of `IsLocalFourierChartExchange`.
- `localFourierGlobalVanishingTriangle_distinguished`: the global vanishing-cycles triangle is
  distinguished.
- `isZero_localFourierStrictPoint_globalSpecial`: the first vertex of the global triangle,
  pulled back along `sp` and then to `x`, is zero. This follows from
  `isZero_localFourierGlobalKernel_specialStalk` and the composition of pullbacks
  (`localFourierStrictPoint_comp`).
- `nearbyCycles_localFourierStrictKernelIso_naturality`: the local nearby cycles of the
  naturality square `localFourierStrictKernelIso_naturality` (module
  `LocalFourierStrictKernelNaturality`).
- `localFourierChartComparison_naturality_of_triangles`: the main square, for given morphisms of
  triangles. These are `σ`, lifting `Φ(g)` for `S₀`; `β` and `β'`, lifting the strict kernel
  identifications for `T`; `γ`, lifting `L(pl)^*(TK(y))` for `T`; and `τ`, `τ'`, the shift
  comparisons with third components `θ`, `θ'`. It is `map_mapTriangle_hom₃_comp_eq_of_isZero`
  with `F = L(sp)^*` and `G = L(x)^*`. The three squares of second components are the naturality
  of `pullbackExchange`, the nearby cycles of the kernel square, and
  `chartNearbyShiftIso_naturality` (module `LocalFourierOriginNaturalityLemmas`).
- `localFourierChartComparison_naturality`: the morphisms of triangles exist. `σ` comes from
  `S₀.IsFunctorial`, `β`, `β'` and `γ` from `T.2` (`IsSystem`), and `τ`, `τ'` from `hθ` and `hθ'`.

## Implementation notes

The module erases the instance `ModuleObjectRingedComparison.coefficientMonoid`, which is
imported here. With it, the ring objects `condensedRingObj Λ X` would get a monoid structure
whose term differs from the one in the Library's definitions (`Functor.monObjObj`). The module
`FourierEndZeroExtension` erases the same instance.

`isLocalFourierChartExchange_hom₂` is proved with `exact_unchecked`, a local tactic that leaves
the conversion to the kernel. It is copied from the module `FourierStrictExchangeCoherence`
(private definitions `appR`, `compR`, `mapR`, `objR`, `homR`, `isoHomR`, `isoInvR` and
`regularize`). The elaborator's check of this conversion between the second clause of
`IsLocalFourierChartExchange` and the stated equation exceeds the heartbeat limit.

## References

- G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
  Weil*, Publ. Math. IHÉS 65 (1987), (2.4.2) and Lemme (2.4.2.1), printed p. 162.
- P. Deligne, *Le formalisme des cycles évanescents*, in *Groupes de monodromie en géométrie
  algébrique (SGA 7 II)*, LNM 340 (1973), Exposé XIII, (2.1.1)–(2.1.2), printed pp. 98–100.

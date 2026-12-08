# Assembly of the finite-origin phase lift

Module `Langlands.Correspondence.Laumon.LocalFourierOriginPhaseLiftAssembly`. It imports
`LocalFourierOriginChartNaturality`, `LocalFourierOriginStalkIso`,
`LocalFourierOriginStalkEquivariance`, `LocalFourierPerverseInfinityStalk`,
`LocalFourierGlobalMonodromyReduction`, `LocalFourierOriginPhaseLiftInputs`,
`LocalFourierOriginPhaseLift`, `StationaryPhaseProof`, `InfiniteChartLisseVanishingProof` and
`LocalFourierLisseLiftProperties`.

## Auxiliary lemmas

- `paste_squares`: from commutative squares `r₁ ≫ m = n ≫ r₂` and `m ≫ d₂ = d₁ ≫ s`, the pasted
  square `n ≫ r₂ ≫ d₂ = r₁ ≫ d₁ ≫ s` follows. `paste_squares_of_eq` does the same with the last
  edge `s` replaced by an equal morphism `s'`.
- `homology_pointComplexMap_square`: a commutative square of complexes over `Spec F` gives a
  commutative square of degree `n` cohomology of their stalk complexes (`pointComplexMap`).
- `stalkIdentification_trans_naturality`: let `θᵢ : Wᵢ ≃ (localFourierStalkScalars ℓ).obj Mᵢ` be
  linear identifications with `θ₂ ∘ f = a ∘ θ₁`, and let `ρᵢ : Mᵢ ≅ Nᵢ` be isomorphisms with
  `a ≫ ρ₂ = ρ₁ ≫ b`. Then the composites `θᵢ ≪≫ ρᵢ` (after scalar extension) intertwine `f` and
  `b`.

## Main result

`localFourierOriginPhaseLift_of_chartNaturality` assumes the five premises of
`LocalFourierOriginPhaseLiftReductionStatement`:
`InfiniteFourierTargetMonodromyNaturalStatement`, `InfiniteFourierGmSingularPointsStatement`,
`LocalFourierChartFunctorialComparisonStatement`, `LocalFourierChartComparisonStatement` and
`LocalFourierTameVanishingStatement`. It also assumes `ψ ≠ 1` and the hypothesis `hb` below. Under
these assumptions the theorem proves the conclusion of that statement. Let `K : C ⥤ Dᵇc(𝔸¹)` and
`V : C ⥤ LocalFourierEndLisse k ℓ .zero` be functors and `q` a natural transformation from the
shifted restriction of `K` to the trait at the origin to the extension by zero of `V`. Suppose each
`K X` is perverse with lisse cohomology sheaves on `𝔾_m` and tame degree `-1` cohomology at
infinity. Suppose also that each `q X` is the second arrow of a distinguished triangle whose first
vertex is pulled back from `Spec k`. Then, for every local Fourier system `S`, the functor
`X ↦ 𝓗⁻¹(F(K X))|η_∞'` (`K ⋙ boundedConstructibleArithmeticFourier k ℓ ψ ⋙
lineEndCohomologyFunctor k ℓ .dualInfinity (-1)`) lifts the phase `(0, ∞')` on the inputs `V`
(`IsLocalFourierLisseLift ℓ ψ .zeroInfinity S V _`). That is, the arithmetic monodromy of each value
is identified with the Fourier stalk `F^(0,∞')(V X)`, compatibly with the Galois actions of `S`
and naturally in `X`. This is Laumon's (2.3.3.1) at the phase `(0, ∞')`, with the stalk
comparison of Lemme (2.4.2.1) (Laumon 1987).

The hypothesis `hb` is the naturality of the chart comparison at `(0, ∞')` after pullback to the
closed point `localFourierStrictPoint k`. Fix functorial vanishing-cycle maps `S₀` for the global
chart, a local Fourier system `T` and a kernel identification `bc`. Let `g : K₁ ⟶ K₂` and
`y : Y₁ ⟶ Y₂` be maps, and let `dᵢ : SR(Kᵢ)[-1] ⟶ Yᵢ` be maps with `SR(g)[-1] ≫ d₂ = d₁ ≫ y`. For
chart exchanges `tᵢ` and shift comparisons `θᵢ` that satisfy their defining properties, the chart
comparisons for `(Kᵢ, dᵢ, tᵢ, θᵢ)` intertwine `sp^*(S₀(pg^*(GK(g))))` with
`T(pl^*(TK(y)))[2]` after pullback to the point.

## Proof

For an object `X`, the identification is the composite `θ₁ ≪≫ R ≪≫ d`:

1. `θ₁` is the natural identification of the generic monodromy at `∞'` with degree `-1` of the
   nearby stalk, given by `InfiniteFourierTargetMonodromyNaturalStatement` in degree `-1`.
2. `R` is degree `-1` of the restriction of the nearby stalk to the stalk at `(0, ∞')`, given by
   `zeroInfinityStalkRestrictionIso`. It is an isomorphism by
   `isIso_homology_infiniteFourierStalkRestriction_zeroInfinity`. That lemma takes the singular
   points of `𝔾_m`, the stationary phase `fourierInfinityStationaryPhase` on the open set
   `gmOpen k`, and the vanishing of the stalk at `(∞, ∞')`. This vanishing is
   `isZero_infinityInfinity_globalStalk_of_isTame`, which needs the tameness of the input.
3. `d` is the comparison of stalks at the origin, `localFourierOriginStalkMap`, built from the
   system, exchanges and shift comparisons that the chart functorial comparison provides. It is an
   isomorphism by `isIso_localFourierOriginStalkMap` with the lisse vanishing
   `infiniteFourierLisseVanishing` and the triangle hypothesis.

The equivariance (`IsLocalFourierStalkIdentification.trans_iso`) combines three facts. The first
is the equivariance of `R` (`zeroInfinityStalkRestrictionIso_comm`), using that the global action
does not depend on the vanishing-cycle maps (`localFourierGlobalStalkAction_zeroInfinity_eq`). The
second is the equivariance of `d` (`localFourierOriginStalkMap_comm`). The third is the canonicity
of the local action, which replaces the system by `S` (`isLocalFourierStalkCanonical`).

For the naturality along `g : X ⟶ Y`, the proof pastes two squares with `paste_squares_of_eq`.
The first is the square of `R` from the naturality clause of the stationary phase. The second is
the square of `d` from `localFourierOriginStalkMap_naturality`, whose hypothesis is `hb` applied to
`K.map g`, `V.map g` and the naturality of `q`. `localFourierStalkMap_eq_of_systems` then replaces
the system by `S`. `stalkIdentification_trans_naturality` combines the pasted square with the
naturality clause of `θ₁`. Hypotheses whose types come from different elaborations of the same
derived-category terms are passed through `opaque_cast` (module `Langlands.Tactic.OpaqueExpand`),
so that the kernel checks the unfoldings.

# Normal-level invariants of the CM `λ`-adic level cohomology

`Langlands/Shimura/PEL/HarrisTaylorCMLambdaNormalInvariants.lean`, namespace
`Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel`.

This module proves `CMHarrisLambdaNormalInvariantsStatement`
(`Langlands.Shimura.PEL.HarrisTaylorCMLambdaNormalInvariantsStatement`), finite-level Galois
descent for the `λ`-adic cohomology `H^d(S_U ×_F F̄, W)_λ` of the CM Shimura varieties
(Harris–Taylor 2001, III.2, p. 96). Write `H = cmHarrisLambdaLevelCohomology … l degree`, the
`λ`-adic level cohomology as a presheaf on transporters of small CM levels. For small CM levels
`V ≤ U` with `V` normal in `U`, the map `H(V ⟶ U)` of the inclusion is injective, and its image
is the set of classes at level `V` fixed by the maps `H(⟨g⁻¹⟩)` of the inverse right translations
`smallCMNormalInverseArrow D U V hVU g : V ⟶ V` for all `g ∈ U`. The theorem
`cmHarrisLambdaNormalInvariants` proves the statement for all of its binders, under the
hypotheses of the published CM tower that the statement itself carries.

## Declarations

- `cmHarrisLambdaLevelCohomology_map_hom_hom`: for a transporter `b : V ⟶ U` and any morphism
  `g : ⟨V, n⟩ ⟶ ⟨U, n'⟩` of scaled levels with transporter `b`, the underlying linear map of
  `H.map b.op` is `(ℓ ^ (n' - n))⁻¹ • ((lim.map (cmHarrisScaledStageConj … degree g)).hom.hom)
  .baseChange Λ`, where `Λ = FiniteCompletion K l.1` and `ℓ` is the coefficient prime of `p` in
  `Λ`.
- `smallCMSelfInverseArrow_eq_restrictedSelfArrow`: the inverse right translation by `g ∈ U` on
  `U` is the level arrow `CompactOpenLevel.restrictedSelfArrow` of the element `g⁻¹ ∈ U`.
- `cmHarrisLambdaLevelCohomology_normal_invariants U V hVU e he`: the conclusion of the statement
  for `V` normal in `U`, a `Fintype` structure on `U / V` and an admissible exponent `e` of the
  inclusion.
- `cmHarrisLambdaNormalInvariants`: `CMHarrisLambdaNormalInvariantsStatement … l degree`.

## Proofs

`cmHarrisLambdaLevelCohomology_map_hom_hom` rewrites `H.map b.op` with
`cmHarrisLambdaLevelCohomology_map` (the rescaled map `cmScaledDescentMap` of the least
admissible exponent), then with `cmScaledDescentMap_eq`, which computes the rescaled map with any
morphism `g` of scaled levels with transporter `b`, given the compatibilities of the scaled
comparisons with raising and shifting the exponent (`cmHarrisScaledLambdaComparison_raise`,
`cmHarrisScaledLambdaComparison_shift`). Then `cmScaledTransport_cmHarrisScaledLambdaComparison`
writes the map of `g` as the extension of scalars of the limit of the stagewise maps, and
`cmHarrisScaledStageConj_eq` names them.

`cmHarrisLambdaLevelCohomology_normal_invariants` applies
`Langlands.LinearAlgebra.injective_and_range_eq_fixed_of_baseChange` over
`R = HarrisCoefficientIntegers K p` and the characteristic-zero field `Λ`, with:

- `R = ∏_{v | p} O_v`, the product over the finite places `v` of `K` above `p` of the valuation
  rings `O_v = CoefficientIntegers v = v.adicCompletionIntegers K` of the completions `K_v`, and
  `Λ = K_λ` (`λ = l.1`) is an `R`-algebra through `harrisCoefficientComponentMap K p l`: the
  projection to the `λ`-component `O_λ` followed by the inclusion `O_λ ⊆ K_λ`;
- `R₀ = (lim.map ι).hom`, for `ι` the stagewise map of the inclusion `⟨V, e⟩ ⟶ ⟨U, 2e⟩`
  (`cmScaledInclusion D ρ p hVU e e he`);
- `S g = (lim.map σ_g).hom`, for `σ_g` the stagewise map of the translation `⟨V, 0⟩ ⟶ ⟨V, e⟩` by
  `g` (`cmScaledNormalInverseArrow`), and representatives `γ ↦ γ.out` of `U / V`;
- the trace `τ = StagewiseTrace.limitTrace` of the stage traces `cmHarrisNormalStageTrace` with
  `a = ℓ ^ e` and `M = ℓ ^ e · |U / V|`. Its hypotheses are
  `cmHarrisScaledStageConj_inclusion_comp_trace` and `cmHarrisNormalStageTrace_comp_inclusion` of
  `Langlands.Shimura.PEL.HarrisTaylorCMNormalStageTrace`, and
  `StagewiseTrace.lim_map_hom_comp_limitTrace` and `StagewiseTrace.limitTrace_comp_lim_map_hom`
  give `R₀ ≫ τ = N₁ • 𝟙` and `τ ≫ R₀ = N₂ • ∑ γ, S γ.out` with `N₁ = a · M · M` and `N₂ = M · a`;
- `r = H(V ⟶ U)` and `h g = H(⟨g⁻¹⟩)`, which by `cmHarrisLambdaLevelCohomology_map_hom_hom`
  are `(ℓ ^ e)⁻¹ • Λ ⊗ R₀` (exponent difference `e + e - e`) and `(ℓ ^ e)⁻¹ • Λ ⊗ S g` (exponent
  difference `e - 0`).

The remaining hypothesis `h g ∘ r = r` is functoriality of `H`: the translation by `g` on `V`
followed by the inclusion equals the inclusion followed by the translation by `g` on `U`
(`smallCMNormalInverseArrow_comp_inclusion`); the latter is the level arrow of `g⁻¹ ∈ U`
(`smallCMSelfInverseArrow_eq_restrictedSelfArrow`), on which `H` is the identity
(`isLevelTrivial_cmHarrisLambdaLevelCohomology`). The nonvanishing conditions use that `ℓ` is
nonzero in `ℕ` and in `Λ` (`harrisCoefficientPrime_ne_zero`,
`harrisCoefficientPrime_ne_zero_completion`), that `U / V` is nonempty, and that `Λ` has
characteristic zero (it is a `K`-algebra with injective structure map).

`cmHarrisLambdaNormalInvariants` introduces `U`, `V`, `hVU` and the normality instance, makes
`U / V` a `Fintype` from its finiteness (`smallCMResidualGroup_finite`), and applies the previous
theorem with the least admissible exponent `cmHarrisLatticeExponent D ρ p (smallCMInclusion D hVU)`
(admissible by `cmHarrisLatticeScaled_exponent`).

## Supporting modules

The proof uses the following modules, all of which have their own pages:

- `Langlands.Geometry.EtaleTorsorGaloisCovering`, `EtaleTorsorSectionTrace`,
  `EtaleTorsorCohomologyTrace`, `EtaleTorsorInverseImageTrace`, `EtaleTorsorStageTrace`: the trace
  on étale cohomology along a finite geometric étale torsor and its composites with pullback.
- `Langlands.Geometry.EtaleInverseImageTrivialFactors`: coherence of inverse-image comparisons.
- `Langlands.Shimura.Coefficients.EtaleTransportReverse`: reverse transport maps of associated
  sheaves.
- `Langlands.Shimura.PEL.HarrisTaylorCMNormalReverse`, `HarrisTaylorCMNormalReverseTransport`,
  `HarrisTaylorCMNormalReverseGeometric`, `HarrisTaylorCMNormalStageTrace`: the reverse
  coefficient maps of the inclusion of CM levels, the deck identity and the stagewise traces.
- `Langlands.CategoryTheory.StagewiseTrace`: passing from stagewise traces to the limit.
- `Langlands.LinearAlgebra.TraceRangeInvariants`: the linear algebra of descent with a trace.

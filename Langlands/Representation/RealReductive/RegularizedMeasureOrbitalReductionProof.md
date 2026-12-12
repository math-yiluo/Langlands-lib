# Proof of the reduction for orbital integrals of functions with the traces of a central measure on `K`

Module: `Langlands.Representation.RealReductive.RegularizedMeasureOrbitalReductionProof`,
namespace `Langlands.RealReductive`.

## Main result

`regularizedMeasureOrbitalReduction R : RegularizedMeasureOrbitalReductionStatement R`, for
every `R : RealReductiveGroup 𝔸 G` and every Borel measurable structure on `⊤ : Subgroup G`.

The comparison of the two regularized families follows the proof of Theorem 2.2 in
Clozel–Labesse, *Orbital integrals and distributions* (2011), pp. 109–110. The
multiplier limit and the orbital approximation enter through the hypotheses of
the reduction.

## Auxiliary results

* `hasTraceOn_top_of_multiplier`: if `π(f')` maps every Harish-Chandra vector `x` to
  `t • π(f) x` (`f'` continuous with compact support) and `π(f)` has trace `c`, then `π(f')`
  has trace `t * c`. The integrated operator of `f'` exists (`exists_hasIntegratedOperator`),
  agrees with `t • π(f)` on the dense Harish-Chandra space (`dense_harishChandraSpace`), hence
  everywhere.
* `RealReductiveGroup.splitComponent_coe_eq_one`: for `G` of inner type with `⁰G = G`, the
  split component `A_G` is trivial, since `⁰G × A_G → G`, `(x, a) ↦ x a`, is injective
  (`splitComponentProduct`) and `(a, 1)`, `(1, a)` have the same image.
* `RealReductiveGroup.mem_testFunction_one`: then every smooth compactly supported function on
  `G` lies in `TestFunction R 1`.
* `RealReductiveGroup.integral_top_map`: with `⁰G = G`, integrals over `⊤` against the image
  `e_* μ` of a measure `μ` on `⁰G` (`e = Subgroup.continuousMulEquivOfEq`) are integrals over
  `⁰G` against `μ`.
* `RealReductiveGroup.integrable_mul_of_hasCompactSupport`: with `⁰G = G`, a continuous
  compactly supported function times a continuous function is integrable on `⁰G`.

## The proof

Let `f` have the traces of `φ dk` on all admissible representations of finite length, and let
`μ' = e_* μ` be the Haar measure on `⊤` corresponding to `μ`. The connected real points are of
inner type (`connectedRealPointsInnerType`). Input 2, for `μ'`, gives multipliers `α_j` and
maps `M`, `M'`; put `f_j = M'(α_j) f` (`f` is a bi-`K`-finite test function) and
`g_j = M(α_j) a`, where `a ∈ R(𝔤, K)` is the operator of `φ dk`
(`densityOperator_mem_kFiniteDistributionAlgebra`).

**Regular orbital integrals of `f_j − g_j` vanish.** Iwasawa coordinates exist
(`nonempty_iwasawaCoordinates_of_jointEigenspaces`), `f_j − g_j ∈ TestFunction R 1`, and its
restriction to `⁰G` is a Schwartz function (`schwartzSpace_restrict_testFunction`). Input 1 is
applied with the trivial character of `A_G`. For an irreducible tempered `τ` with regular
character `Θ`: `τ` is admissible (`isAdmissibleLC_of_isUnitaryOnZeroGroup`, `A_G` being
trivial), its Harish-Chandra module (`isHarishChandraModuleOf_harishChandra`) is irreducible
(`isTopologicallyIrreducibleLC_iff_isIrreducibleGKModule`), hence of finite length
(`GKModule.hasFiniteLength_of_isIrreducible`), and has an infinitesimal character `χ`
(`exists_hasSpecifiedInfinitesimalCharacter_of_isIrreducible`). The hypothesis on `f` gives
`c` with `tr τ(φ dk) = tr τ(f) = c`; with `t = α_j.transform (χ Ω)`, clause (M1) gives
`tr τ(f_j) = t c` (`hasTraceOn_top_of_multiplier`) and `tr τ(g_j) = t c`
(`hasTraceOn_top_of_densityOperator`), over `⊤` for `μ'` and then over `⁰G` for `μ`
(`HasTraceOn.map_equiv`, `HasTraceOn.of_map_equiv`). The regular character gives the same
traces as `∫ f_j Θ dμ` and `∫ g_j Θ dμ` (`IsRegularCharacterFunction`, uniqueness of traces
`HasTraceOn.eq`), so `∫ (f_j − g_j) Θ dμ = 0`, with integrable integrand.

**Integrals against the approximations.** For a smooth `ϕ` with `∫ (f_j − g_j) ϕ dμ = 0` for
all `j`: `∫ f_j ϕ dμ = ∫ g_j ϕ dμ` (both integrable), `∫ f_j ϕ dμ → ∫ f ϕ dμ` by (L2) and
`∫ g_j ϕ dμ → ∫_K φ ϕ dk` by (L1), the integrals over `⊤` being moved to `⁰G` by
`integral_top_map`; so `∫ f ϕ dμ = ∫_K φ ϕ dk`.

**Conclusion.** For regular `γ` and orbital measure data `m`, input 3 gives `ϕ_n`; by its
clause 1 and the vanishing above, `∫ f ϕ_n dμ = ∫_K φ ϕ_n dk` for every `n`. By its clause 2,
`∫ f ϕ_n dμ → O_γ(f)`. If `γ` is not elliptic regular, clause 3 gives `∫_K φ ϕ_n dk → 0`, so
`O_γ(f) = 0`. If `γ = k ∈ K` is elliptic regular, multiplying by
`m(Z) · det(1 − Ad(k) | 𝔭)` and using clause 3 gives
`m(Z) · det(1 − Ad(k) | 𝔭) · O_k(f) = φ(k)`, by uniqueness of limits.

## Dependencies

Besides the input statements, the proof uses the modules `BiKFiniteTrace` (`exists_hasIntegratedOperator`,
`continuous_hasCompactSupport_top`, `continuous_hasCompactSupport_of_mem_smoothTestFunctions`,
`HasTraceOn.eq`), `CasimirMultiplierTrace` (`hasTraceOn_top_of_densityOperator`,
`densityOperator_mem_kFiniteDistributionAlgebra`,
`exists_hasSpecifiedInfinitesimalCharacter_of_isIrreducible`,
`GKModule.hasFiniteLength_of_isIrreducible`) and `SubgroupTraceTransport`
(`Subgroup.continuousMulEquivOfEq`, `HasTraceOn.map_equiv`, `HasTraceOn.of_map_equiv`).

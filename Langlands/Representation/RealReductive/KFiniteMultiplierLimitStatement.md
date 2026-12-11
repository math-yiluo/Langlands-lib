# Casimir multipliers tending to the identity

Module: `Langlands.Representation.RealReductive.KFiniteMultiplierLimitStatement`, namespace
`Langlands.RealReductive`.

This file states the theorem and does not prove it.

## Statement

`KFiniteMultiplierLimitStatement R`, for a real reductive group `R : RealReductiveGroup 𝔸 G`
and a measurable structure on `⊤ : Subgroup G` that is Borel (instance arguments
`[MeasurableSpace (⊤ : Subgroup G)] [BorelSpace (⊤ : Subgroup G)]`): if `G` is of inner type
(`R.IsInnerType`), there are an invariant
form `B : R.CasimirForm` of Cartan type, a basis `Y` of `𝔤` with signs `s'` adapted to `B`
(`B.IsAdaptedBasis Y s'`) and a proof `hΩ` that the Casimir element `Ω = R.casimir Y s'` is
central, such that for every Haar measure `μ` on `⊤` there are

* linear maps `M α : R.kFiniteDistributionAlgebra →ₗ[ℂ] R.biKFiniteTestFunctions` and
  `M' α : R.biKFiniteTestFunctions →ₗ[ℂ] R.biKFiniteTestFunctions` for every Casimir
  multiplier `α` (`a_α = M α a`, `φ_α = M' α φ`), and
* a sequence `α : ℕ → CasimirMultiplier`,

with

* **(M1)** for every admissible Hilbert representation `V` with Harish-Chandra module
  `(ρ, dπ)` and infinitesimal character `χ` (`HasSpecifiedInfinitesimalCharacter R dπ χ`), every
  multiplier `α` and every Harish-Chandra vector `x`: `π(a_α) x = α.transform (χ Ω) • y` when
  `y` is the value of `a` at `x` (`R.IsDistributionActionValue`), and
  `π(φ_α) x = α.transform (χ Ω) • π(φ) x`, the operators `π(·)` being integrated over `⊤`
  against `μ` (`HasIntegratedOperator`). This is clause (M1) of `KFiniteMultiplierStatement`.
* **(L1)** for every `K`-finite density `h` on `K` (`R.IsKFiniteDensity h`), every
  `a ∈ R(𝔤, K)` whose operator is `R.densityOperator h` (the measure `h dk`), and every smooth
  `B' : G → ℂ`: `∫_⊤ a_{α_j} B' dμ → ∫_K h B' dk` as `j → ∞`, `dk = R.maximalCompactHaar`.
* **(L2)** for every bi-`K`-finite test function `φ` and every smooth `B' : G → ℂ`:
  `∫_⊤ φ_{α_j} B' dμ → ∫_⊤ φ B' dμ` as `j → ∞`.

So the regularizations `a ↦ a_{α_j}` tend to the identity as distributions, on both domains,
along one sequence of multipliers.

## Inner type

The statement assumes that `G` is of inner type. Clause (M1) speaks only of Harish-Chandra
modules with an infinitesimal character of the whole centre of the enveloping algebra. For `G` of
inner type every irreducible Harish-Chandra module has one. Outside inner type an irreducible
module need not have one, and (M1) would say nothing about it. The statement is used to prove
`RegularizedMeasureOrbitalStatement`, which assumes connected real points (`R.IsConnectedRealPoints`)
and a connected `G`. Either hypothesis gives inner type: `connectedRealPointsInnerType`
(`InnerTypeConnectedProof.lean`) and `RealReductiveGroup.isInnerType_of_connectedSpace`
(`ConnectedInnerType.lean`).

## Relation to `KFiniteMultiplierStatement`

`KFiniteMultiplierStatement R` takes the data `(σ, D, B, Y, s', hΩ)` universally: a smooth
automorphism `σ` preserving `K` (the identity or a transpose-type involution), its differential
`D`, every `σ`-invariant form `B` of Cartan type, every basis `Y`, `s'` adapted to `B` with central
Casimir element, and every Haar measure `μ`. For those data it gives maps `M`, `M'` with clauses
(M1) (multipliers act through `α.transform (χ Ω)`), (M2) (compatibility with convolution by
`R(𝔤, K)`, with `σ`, and the Casimir shift), (M3) (support in the Cartan tube of radius
`α.radius`), and (M4): for every `w₀` a sequence `α_j` with radii tending to `0`, transforms
equal to `1` at every infinitesimal character with `χ(Ω) = w₀`, and the limit of (L1).
`KFiniteMultiplierLimitStatement R` assumes inner type and gives one form `B` with one adapted
basis, and for every `μ` maps `M`, `M'` and one sequence `α_j` with (M1), (L1) and (L2).

Clause by clause:

* **From the limit statement to `KFiniteMultiplierStatement`.** For `G` of inner type, its
  (M1) is (M1) of `KFiniteMultiplierStatement` for `σ = id`, `D = id` and its own form `B` and
  basis `Y`, `s'` (the Lean text of the clause is the same). Its (L1) is the limit in (M4)
  without the radii tending to `0` and without the normalization at `w₀`: the unnormalized
  form of (M4). Nothing else follows: (M2), (M3), the normalization and radii in (M4), and
  every clause for other forms, bases or automorphisms `σ` are not consequences.
* **From `KFiniteMultiplierStatement` to the limit statement.** If some form `B` of Cartan
  type has an adapted basis with central Casimir element, then `KFiniteMultiplierStatement`,
  applied with `σ = id`, `D = id` and that basis and with any `w₀` in (M4), gives maps `M`,
  `M'` and a sequence `α_j` with (M1) and (L1). Clause (L2), the limit for bi-`K`-finite test
  functions `φ_{α_j} → φ`, is not a consequence: `KFiniteMultiplierStatement` says nothing about
  limits of `M' α_j φ`.

So the two statements share (M1) and the unnormalized (M4) for a given adapted basis. The module
`Langlands.Representation.RealReductive.KFiniteMultiplierLimitComparison` names this common part
`KFiniteMultiplierCasimirLimit R` and proves both directions above:
`kFiniteMultiplierCasimirLimit_of_limit` (from the limit statement and inner type) and
`kFiniteMultiplierCasimirLimit_of_multiplier` (from `KFiniteMultiplierStatement` and the
existence of an adapted basis with central Casimir element). One proof
of Arthur's multiplier theorem (Arthur 1983, III.4) gives both: (M1)–(M4) for every form, and
(L2) by the same Paley–Wiener argument as (L1).

## Sources

Arthur, *A Paley-Wiener theorem for real reductive groups*, Acta Math. 150 (1983):
Theorem III.4.1 (p. 85), the Fourier transform is a topological isomorphism of the
`K`-finite test functions onto the Paley–Wiener space; Theorem III.4.2 (pp. 86–88) and
Corollary III.4.3 (p. 88), the multiplier `f ↦ f_γ` of a `W`-invariant compactly supported
distribution `γ` on a Cartan subalgebra, with `π(f_γ) = γ̂(ν_π) π(f)`. Labesse, *Pseudo-coefficients
très cuspidaux et K-théorie*, Math. Ann. 291 (1991), Proposition 4 (p. 611): the same for the
measures `h dk` on `K`, through the Paley–Wiener space. For a sequence `γ_j` of smooth
`W`-invariant densities tending to the Dirac measure at `0`, the transforms `γ̂_j` tend to `1`
with uniform Paley–Wiener bounds, which gives (L1) and (L2).

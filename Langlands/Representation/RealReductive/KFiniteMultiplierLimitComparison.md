# Comparison of the two multiplier statements

Module: `Langlands.Representation.RealReductive.KFiniteMultiplierLimitComparison`, namespace
`Langlands.RealReductive`. It imports `KFiniteMultiplierLimitStatement` (which imports
`KFiniteMultiplierStatement`).

`KFiniteMultiplierStatement` (Arthur's multiplier theorem for `K`-finite test functions and
`K`-finite distributions supported on `K`) and `KFiniteMultiplierLimitStatement` (one sequence
of Casimir multipliers whose regularizations tend to the identity) overlap. This module names the
overlap and proves that each statement gives it. Neither statement implies the other: the page
of `KFiniteMultiplierLimitStatement` lists the clauses that are not consequences.

## The common part

`KFiniteMultiplierCasimirLimit R`, for `R : RealReductiveGroup 𝔸 G` with a Borel measurable
structure on `⊤ : Subgroup G`, says: there are an invariant form `B : R.CasimirForm` of Cartan
type, a basis `Y` of `𝔤` with signs `s'` adapted to `B` (`B.IsAdaptedBasis Y s'`) and a proof
`hΩ` that the Casimir element `Ω = R.casimir Y s'` is central, such that for every Haar measure
`μ` on `⊤` there are linear maps `M α : R.kFiniteDistributionAlgebra →ₗ[ℂ]
R.biKFiniteTestFunctions` and `M' α : R.biKFiniteTestFunctions →ₗ[ℂ] R.biKFiniteTestFunctions`
for every Casimir multiplier `α`, and a sequence `α : ℕ → CasimirMultiplier`, with

* **(M1)** for every admissible Hilbert representation `V` whose Harish-Chandra module
  `(ρ, dπ)` has an infinitesimal character `χ`, every multiplier `α` and every Harish-Chandra
  vector `x`: `π(M α a) x = α.transform (χ Ω) • y` when `y` is the value of `a` at `x`
  (`R.IsDistributionActionValue`), and `π(M' α φ) x = α.transform (χ Ω) • π(φ) x`, the operators
  being integrated over `⊤` against `μ` (`HasIntegratedOperator`);
* **(L1)** for every `K`-finite density `h` on `K`, every `a ∈ R(𝔤, K)` whose operator is
  `R.densityOperator h` and every smooth `B' : G → ℂ`:
  `∫_⊤ (M (α j) a) B' dμ → ∫_K h B' dk` as `j → ∞`, with `dk = R.maximalCompactHaar`.

The text of (M1) is that of clause (M1) in both statements (in `KFiniteMultiplierStatement`
for its form, basis and Haar measure), and (L1) is the limit in clause (M4) of
`KFiniteMultiplierStatement` without the radii tending to `0` and without the normalization of
the transforms at a Casimir eigenvalue `w₀`.

## Results

* `kFiniteMultiplierCasimirLimit_of_limit R h hI`: from
  `h : KFiniteMultiplierLimitStatement R` and `hI : R.IsInnerType`,
  `KFiniteMultiplierCasimirLimit R`. Proof: apply `h` to `hI` and, for each Haar measure, forget
  clause (L2).
* `kFiniteMultiplierCasimirLimit_of_multiplier R h hB`: from
  `h : KFiniteMultiplierStatement R` and `hB`, the existence of a form of Cartan type with an
  adapted basis whose Casimir element is central, `KFiniteMultiplierCasimirLimit R`. Proof:
  take the form and basis from `hB`, apply `h` with the identity automorphism
  (`RealReductiveGroup.SmoothKAutomorphism.refl`, the case `σ = id` of the hypothesis on `σ`),
  the identity map as its differential, and that form and basis; keep (M1); and take the
  sequence `α_j` and its limit (L1) from clause (M4) at `w₀ = 0`, forgetting the radii and the
  normalization.

The second result needs `hB` because `KFiniteMultiplierStatement` quantifies over all forms and
adapted bases and does not assert that one exists.

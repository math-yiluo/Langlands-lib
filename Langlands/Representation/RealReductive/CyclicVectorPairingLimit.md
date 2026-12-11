# The pairing of a translate by `exp(m H_μ)` with a continuous vector, as `m → ∞`

Let `R` be a linear real reductive group of inner type with maximal compact subgroup `K` and
normalized Haar measure `dk` on `K`, `P` a minimal parabolic pair with inducing subgroup
`S = M A N`, half-sum of positive roots `ρ`, and `σ` a unitary representation of `M`. For an
exponent `ν`, the normalized induced representation `π_ν` (`ParabolicPair.normalizedInductionRep`)
acts on the closed subspace of covariant functions in `L²(K, E)`. A continuous covariant `ψ`
on `K` has the vector `x_ψ = ParabolicPair.compactPictureVector ν hψ`. Write
`λ = -ν̄ = ParabolicPair.hermitianDualExponent ν` for the exponent of the dual picture,
`X^χ = compactExtension σ λ χ`, `μ = -Re λ - ρ = Re ν - ρ` with trace dual `H_μ` in the open
positive chamber, `b_t = exp(t H_μ)`, and `Λ_w = oppositeLimit σ λ w` for the opposite-cell
limit function of `w ∈ E` (supported on `K ∩ N̄ S`).

## Results

- `ParabolicPair.inducingRep_splitPartExp`: on `exp X ∈ A` the inducing representation at `λ`
  is the scalar `e^{λ(X) + ρ(X)}`.
- `ParabolicPair.compactExtension_splitPartExp_mul`:
  `X^χ(exp(t H) g) = e^{λ(-t H) + ρ(-t H)} X^χ(b_t g b_t⁻¹)`, `b_t = exp(t H)`.
- `ParabolicPair.continuous_splitFlow`: `g ↦ b_t g b_t⁻¹` is continuous.
- `ParabolicPair.inner_normalizedInductionRep_splitPartExp` (inner type, unitary `σ`): for
  continuous covariant `ψ, χ`,
  `⟪π_ν(exp(t H)) x_ψ, x_χ⟫ = e^{λ(-t H) + ρ(-t H)} ∫_K ⟪ψ(k), X^χ(b_t k b_t⁻¹)⟫ dk`.
- `ParabolicPair.tendsto_integral_inner_compactExtension_splitFlow` (inner type, minimal pair,
  unitary `σ`, `H_μ` in the open chamber): for continuous `ψ` and continuous covariant `χ`,
  `∫_K ⟪ψ(k), X^χ(b_m k b_m⁻¹)⟫ dk → ∫_K ⟪ψ(k), Λ_{χ(1)}(k)⟫ dk` as `m → ∞` in `ℕ`.
- `ParabolicPair.stronglyMeasurable_oppositeLimit`: `k ↦ Λ_{χ(1)}(k)` is strongly measurable.
- `ParabolicPair.exists_vector_ae_eq_oppositeLimit`: for every exponent `ν`, some vector of the
  induced Hilbert space at `ν` is represented almost everywhere by `Λ_{χ(1)}`.
- `ParabolicPair.inducingRep_inv_apply_ne_zero`: `π_λ(s)⁻¹ w ≠ 0` for `w ≠ 0`.
- `ParabolicPair.ne_zero_of_ae_eq_oppositeLimit` (minimal pair): if `w ≠ 0`, an `L²` function
  represented almost everywhere by `Λ_w` is nonzero.

## Proofs

Pairing formula: the translate of `x_ψ` by `g = exp(t H)` is the vector of the continuous
function `k ↦ F_ν^ψ(g⁻¹ k)` (`ParabolicPair.normalizedInductionRep_compactPictureVector`), so the
`L²` pairing is `∫_K ⟪F_ν^ψ(g⁻¹ k), χ(k)⟫ dk`. The invariance of the compact pairing of the
pictures at `ν` and `-ν̄` (`ParabolicPair.integral_inner_compactExtension_hermitianDual`, in
the module `InductionCompactPairing`) turns this into `∫_K ⟪ψ(k), X^χ(g k)⟫ dk`, and
`X^χ(exp(t H) k) = e^{λ(-t H) + ρ(-t H)} X^χ(b_t k b_t⁻¹)` because
`exp(t H) k = (b_t k b_t⁻¹) exp(t H)` and the inducing representation is scalar on `A`.

Limit: the integrands converge pointwise on `K`
(`ParabolicPair.tendsto_compactExtension_splitFlow`) and are dominated by the constant
`‖ψ‖_∞ ‖χ‖_∞` (`ParabolicPair.norm_compactExtension_splitFlow_le`), and `dk` is finite, so
dominated convergence applies (`MeasureTheory.tendsto_integral_of_dominated_convergence`).
Measurability: `Λ_{χ(1)}` is the pointwise limit of the continuous functions
`k ↦ X^χ(b_m k b_m⁻¹)` on the second-countable space `K`. It is bounded
(`ParabolicPair.norm_oppositeLimit_le`), hence in `L²(K)`, and covariant
(`ParabolicPair.isCompactCovariant_oppositeLimit`); so its `L²` class lies in the covariant
subspace (`ParabolicPair.normalizedInductionSpace_eq_compact`,
`ParabolicPair.mem_normalizedInductionCompact_iff`, using the right invariance of `dk`).
Nonvanishing: `K ∩ N̄ S` is an open neighbourhood of `1` in `K`
(`ParabolicPair.isOpen_oppositeCell`), so it has positive Haar measure, and on it `Λ_w` takes the
values `π_λ(s)⁻¹ w ≠ 0`.

## Source

Wallach, *Real Reductive Groups I* (1988), §5.3 (printed pp. 144–148): Theorem 5.3.4 identifies
the leading behaviour of `⟨π(a) f, w⟩` along `a = exp(t H)` in the positive chamber with the
intertwining integral of Lemmas 5.3.1–5.3.3, which is nonzero (Lemma 5.3.1 (2)). The results
here are the compact-picture form used in this Library: the limit of the rescaled pairings is
`⟨x, Λ_{χ(1)}⟩`, and `Λ_w` is nonzero for `w ≠ 0`.

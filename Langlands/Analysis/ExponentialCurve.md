# The derivative of the exponential along a curve in a Banach algebra

Module: `Langlands.Analysis.ExponentialCurve` (namespace `Langlands.Analysis.OperatorExp`).

Let `𝔸` be a normed real algebra, `L` a real normed space and `j : L →L[ℝ] 𝔸` a continuous
linear map. The left multiplications by `j Z` form an action of `L` on `𝔸` to which the
abstract exponential series of `Langlands.Analysis.OperatorExponential` applies. Its
exponential series is the exponential of `𝔸`. The `dexp` formula of that module then yields
the derivative of `s ↦ exp (j (μ s))` along a curve `μ`. The module uses this to identify the
"correction term" `psi` of a curve of exponentials. This is the classical formula
`d/ds exp(Z(s)) = exp(Z(s)) · ((1 - e^{-ad Z})/ad Z)(Z'(s))` for the differential of the
exponential map, in the form needed to compare two curves.

## Definitions

- `mulOp j : L →ₗ[ℝ] End 𝔸`, `mulOp j Z a = j Z * a`.

## Main results

- `mulOp_pow_apply`: `(mulOp j Z)ⁿ a = (j Z)ⁿ * a`. `norm_word_mulOp_le`:
  `‖j Z₀ ⋯ j Z_{n-1} a‖ ≤ ‖j‖ⁿ (∏ ‖Zᵢ‖) ‖a‖`.
- `factorialBound_mulOp`: for every `R > 0`, `FactorialBound id (mulOp j) R` holds. The
  words grow geometrically, so the factor `n!` is not needed.
- `opExp_mulOp` (`𝔸` complete): `opExp id (mulOp j) Z a = exp (j Z) * a`.
- `psi_eq_of_exp_eq` (`𝔸` complete, `L` finite-dimensional). Suppose `j` is injective and
  carries a bilinear bracket `br` on `L` to the commutator,
  `j (br X Y) = j X j Y - j Y j X`. Let `μ` have derivative `μ'` at `t`, and suppose
  `exp (j (μ s)) = a * exp (s • j Y)` for all `s` near `t`. Then
  `psi (br(·, μ t)) μ' = Y`.

## Proofs

- `opExp_mulOp`: both sides are the series `∑ (n!)⁻¹ (j Z)ⁿ a`, i.e. Mathlib's `exp_eq_tsum`
  multiplied on the right by `a` (`Summable.tsum_mul_right`).
- `psi_eq_of_exp_eq`. Take `R = 1/(‖μ t‖ + 1)`, so that `R ‖μ t‖ < 1`, and
  `θ = br(·, μ t)`. Then `mulOp j (θ X)` is the commutator of `mulOp j X` and
  `mulOp j (μ t)`. The chain rule `hasDerivAt_opExp_comp` of `OperatorExponential`, applied
  to the vector `1`, gives the derivative `exp (j (μ t)) * j (psi θ μ')` of
  `s ↦ exp (j (μ s))` at `t`. The right-hand side `s ↦ a exp (s j Y)` has derivative
  `a exp (t j Y) j Y = exp (j (μ t)) j Y` (`hasDerivAt_exp_smul_const`). The two functions
  agree near `t`, so the derivatives are equal (`HasDerivAt.unique`). Cancelling the unit
  `exp (j (μ t))` and using injectivity of `j` gives `psi θ μ' = Y`.

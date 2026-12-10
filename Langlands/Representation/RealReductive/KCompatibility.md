# Compatibility of the exponential series with the action of `K`

Module: `Langlands.Representation.RealReductive.KCompatibility`
(namespace `Langlands.RealReductive.UnitaryCompletion`).

Setting: `R` is a linear real reductive group with `K = R.maximalCompact`, `𝔤 = R.lieAlgebra`,
`𝔨₀ = R.realKAlgebra`. `(ρ, π)` is a `(𝔤_ℂ, K)`-module on `V` (`R.IsGKModule ρ π`), and
`b : InvariantPositiveForm ρ` a positive definite `K`-invariant Hermitian form. `S` is a skew
series on the completion `H` of `(V, b)` (`Langlands.Analysis.SkewExponential`) whose dense map
is the canonical embedding (`hι : S.ι = FormCompletion.embed _`) and whose operators are
`X ↦ π(1 ⊗ X)` (`hop : S.op = lieOp R π`), for instance `UnitaryCompletion.skewSeries`.
`kRep b` is the unitary representation of `K` on `H` extending `ρ`. The module relates the
isometries `S.U Z` (defined for `S.R ‖Z‖ < 1`) to `kRep b`.

## Main results

- `rho_lieOp_pow`: `ρ(k) π(1 ⊗ Z)ⁿ = π(1 ⊗ Ad(k) Z)ⁿ ρ(k)`, where
  `Ad(k) = R.maximalCompactAdjoint k`.
- `kRep_ser`: `kRep b k (S.ser Z v) = S.ser (Ad(k) Z) (ρ k v)` for `v ∈ V`, when `S.R ‖Z‖ < 1`
  and `S.R ‖Ad(k) Z‖ < 1`. Here `S.ser Z v = ∑ (n!)⁻¹ ι (π(1 ⊗ Z)ⁿ v)`.
- `kRep_U` (`K`-equivariance of the isometries): under the same conditions,
  `kRep b k (S.U Z x) = S.U (Ad(k) Z) (kRep b k x)` for all `x ∈ H`.
- `U_eq_kRep_exp`: for `W ∈ 𝔨₀` with `S.R ‖W‖ < 1`, `S.U W x = kRep b (exp W) x` for all
  `x ∈ H`. Here `exp W ∈ K` by `R.exp_mem_maximalCompact`.

## Proofs

- `rho_lieOp_pow` is induction on `n` from the last axiom of `IsGKModule`,
  `ρ(k) π(X) = π(Ad(k) X) ρ(k)`, with `R.pairAdjoint k (1 ⊗ Z) = 1 ⊗ Ad(k) Z`.
- `kRep_ser`: `kRep b k` is continuous and linear, so it passes through the convergent series
  (`hasSum_ser`). On `ι (V)` it acts by `ρ(k)` (`FormCompletion.extendRep_embed`); then
  `rho_lieOp_pow` is applied termwise.
- `kRep_U`: both sides are continuous in `x` and agree on the dense subspace `ι(V)` by
  `kRep_ser` and `U_ι`. The extension principle `SkewSeries.ext_ι` concludes.
- `U_eq_kRep_exp`. Write `γ(t) = exp (t W) ∈ K` and put
  `D(t) u = ι (ρ(γ(t)) u) - S.U (t W) (ι u)` for `u ∈ V` and `t ∈ [0, 1]`; the first term is
  `kRep b (γ(t)) (ι u)`. Then `D(0) = 0` and `‖D(t) u‖ ≤ 2 ‖ι u‖`. Each of the two families
  differentiates to the same family applied to `π(1 ⊗ W) u`:
  - `t ↦ ι (ρ(γ(t)) u)` has derivative `ι (ρ(γ(t)) (π(1 ⊗ W) u))`. This is the derivative of
    the `K`-orbit of a vector of `V` along the one-parameter subgroup `γ` of `K`: its tangent
    vector is `1 ⊗ W` (`R.isPairTangent_maximalCompactOneParameter`), and the third axiom of
    `IsGKModule`, applied at `0` and translated by `γ(t)`, differentiates matrix coefficients.
    The orbit of a `K`-finite vector stays in a finite-dimensional subspace, so the weak
    derivative is a derivative in `H` (`FormCompletion.hasDerivAt_orbit_of_isFiniteVector`).
  - `t ↦ S.U (t W) (ι u)` has derivative `S.U (t W) (ι (π(1 ⊗ W) u))` for `S.R ‖t W‖ < 1`
    (`SkewSeries.hasDerivAt_U_smul`, the derivative of the exponential series along a line).

  Subtraction gives `D'(t) u = D(t) (π(1 ⊗ W) u)`. Uniqueness for this equation
  (`OperatorExp.eq_zero_of_hasDerivAt_op`, using the factorial bound of `S` and
  `S.R ‖W‖ < 1`) gives `D(1) = 0` on `V`, that is `kRep b (exp W) (ι v) = S.U W (ι v)`.
  Density of `ι(V)` (`SkewSeries.ext_ι`) extends the equality to all `x`.

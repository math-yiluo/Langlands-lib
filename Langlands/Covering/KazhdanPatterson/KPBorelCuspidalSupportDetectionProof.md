# Detection by the Borel constant term and the cuspidal components

`Langlands.KazhdanPatterson.kpBorelCuspidalSupportDetection` proves
`KPBorelCuspidalSupportDetectionStatement.{u, w}`.

`KPBorelCuspidalSupportDetectionStatement` is the cover analogue of Mœglin–Waldspurger,
Proposition I.3.4 (pp. 45–46). Let `φ` be a smooth metaplectic form on the adelic cover of a
Kazhdan–Patterson cocycle datum (`IsKPSmoothMetaplecticForm`). Suppose its Borel constant term
vanishes, and its cuspidal components along all standard block parabolic subgroups other than the
Borel subgroup vanish (`KPHasVanishingCuspidalComponent`). Then `φ = 0`.

## Proof

The proof composes five Library results.

1. `kpBorelCuspidalSupportDetection_of_step` reduces the target to the induction step
   `KPBlockConstantTermCuspidalStepStatement`, by downward induction on the set of cuts
   of a block shape. The step says: suppose the constant terms of `φ` along all block shapes
   strictly finer than `P` vanish, and the cuspidal component of `φ` along `P` vanishes. Then
   the constant term `φ_P` along `P` vanishes.
2. `kpBlockConstantTermCuspidalStep_of_inputs` derives the step from three statements
   about the test function `χ_b = conj(φ_P) · b(H_P)`, `kpConstantTermTest`. Here `b` is a
   continuous compactly supported cutoff and `H_P` is the block logarithmic height
   `blockLogHeight`.
3. `kpConstantTermTestCuspidal` proves the first statement,
   `KPConstantTermTestCuspidalStatement`: if the constant terms of `φ` along all strictly finer
   block shapes vanish, then `χ_b` is a cuspidal test along `P`.
4. `kpConstantTermTestDecay` proves the second statement, `KPConstantTermTestDecayStatement`.
   Under the same vanishing hypothesis, and for a compactly supported `b`, there are a left Haar
   measure `μ` on the adelic cover and a fundamental domain `F` of `σ(GL_r(K))`. For every `N`,
   the `N`-th power of the adelic matrix height times the pseudo-Eisenstein majorant
   `∑_{γ ∈ P(K) \ GL_r(K)} |χ_b(σ(γ) g)|` has finite integral over `F`.
5. `kpConstantTermTestUnfolding` proves the third statement,
   `KPConstantTermTestUnfoldingStatement`. Suppose `b ≥ 0`, `χ_b` is a cuspidal test along `P`,
   its pseudo-Eisenstein majorant is rapidly decreasing on a fundamental domain `F`, and
   `∫_F φ · E(χ_b) = 0` for the pseudo-Eisenstein series `E(χ_b)`. Then `φ_P · b(H_P) = 0`.

The Lean proof is the term
`kpBorelCuspidalSupportDetection_of_step (kpBlockConstantTermCuspidalStep_of_inputs
kpConstantTermTestCuspidal kpConstantTermTestDecay kpConstantTermTestUnfolding)`.

import Langlands.Global.AdelicEisensteinConstantTermDecayProof
import Langlands.Global.AdelicEisensteinConstantTermWeakApproximationProof
import Langlands.Global.AdelicEisensteinWeakConstantTermApproximationReduction

/-!
# Approximation of Eisenstein series by their weak constant terms on cones

This module proves `EisensteinWeakConstantTermApproximationStatement`: Delorme 2023,
Lemma 5.3 with the weak constant term (4.3), for the Eisenstein series `E(φ, λ)` uniformly for
`λ` in a compact subset of `i𝔞_P^*`.

The proof applies `eisensteinWeakConstantTermApproximationReduction`, which splits
`E − ∑ c_q Φ_q = (E − E_Q) + (E_Q − ∑ c_q Φ_q)` on the cones, to two proved Library results:

* `eisensteinConstantTermDecay` (`EisensteinConstantTermDecayStatement`, Delorme 2023,
  Lemma 3.1), which bounds `E − E_Q` by `δ(b)^{1/2} (1 + R)^m e^{−k s}`;
* `eisensteinConstantTermWeakApproximation` (`EisensteinConstantTermWeakApproximationStatement`),
  which supplies the functions `c_q`, `Φ_q` and bounds `E_Q − ∑ c_q Φ_q` by
  `δ(b)^{1/2} e^{−ε R}`.
-/

namespace Langlands.Global

/-- Delorme 2023, Lemma 5.3 with (4.3), uniformly for `λ = i e(x)` with `x` in a compact set
`C`: there are `ε > 0`, `m`, `B` and finitely many smooth `c_q` and functions `Φ_q`, continuous
in `x` and transforming through the height `H_Q` along subspaces `V_q` mapped onto
`X^*(Q) ⊗ ℝ`, with `‖Φ_q(x, z b ω)‖ ≤ B δ(b)^{1/2} σ(z b ω)^m` and
`‖E(i e(x))(z b ω) − ∑_q c_q(x) Φ_q(x, z b ω)‖ ≤ B δ(b)^{1/2} e^{−ε R}` whenever
`|log |β(b)|| ≤ R` for every simple root `β` and `δ R ≤ log |α(b)|` for every `α ∉ J`. -/
theorem eisensteinWeakConstantTermApproximation :
    EisensteinWeakConstantTermApproximationStatement :=
  eisensteinWeakConstantTermApproximationReduction eisensteinConstantTermDecay
    eisensteinConstantTermWeakApproximation

end Langlands.Global

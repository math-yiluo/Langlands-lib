import Langlands.Global.AdelicEisensteinContinuationProof
import Langlands.Analysis.Meromorphic.ContinuationPrincipleHolomorphicProof
import Langlands.Global.AdelicEisensteinAnalyticSystemReduction
import Langlands.Global.AdelicEisensteinConstantTermDecayReduction
import Langlands.Global.AdelicEisensteinContinuationReduction
import Langlands.Global.AdelicEisensteinSystemDominationProof
import Langlands.Global.AdelicEisensteinUnitaryExponentProof
import Langlands.Global.AdelicEisensteinUnitaryGrowthReduction
import Langlands.Global.AdelicLocalFinitenessProof

/-!
# Decay of Eisenstein series minus their constant term along a standard parabolic

This module proves `EisensteinConstantTermDecayStatement`: Delorme 2023, Lemma 3.1
(Mœglin–Waldspurger 1995, Lemma I.2.10, for a standard parabolic `Q` and
`β_Q = inf_{α ∉ J} α`), applied to the Eisenstein series `E(φ, λ)` uniformly for `λ` in a
compact subset of `i𝔞_P^*`.

The proof composes proved Library results:

* `eisensteinConstantTermDecayReduction`, which derives the statement from the uniform moderate
  growth of the continued series (`EisensteinUnitaryUniformGrowthStatement`) and the subunitary
  exponents of its constant terms (`EisensteinUnitaryExponentStatement`);
* `eisensteinUnitaryUniformGrowthReduction`, which derives the uniform growth from the
  Fréchet-valued meromorphic continuation of Eisenstein series
  (`EisensteinMeromorphicContinuationStatement`, Bernstein–Lapid 2024, Theorem 2.3 (1) and the
  Corollary at the end of §8.6);
* that continuation, from the principle of meromorphic continuation
  (`meromorphicContinuationHolomorphic`), the local finiteness theorem
  (`uniformGrowthLocalFiniteness`) and the domination of the system of Bernstein–Lapid §8.4
  (`eisensteinSystemDomination`);
* `eisensteinUnitaryExponent`, the subunitary exponents (Lapid 2011, Proposition 4, (13) and
  Lemma 6).
-/

namespace Langlands.Global

open Langlands.Analysis.Meromorphic

/-- Delorme 2023, Lemma 3.1, for the Eisenstein series `E(φ, λ)` uniformly for `λ = i e(x)`
with `x` in a compact set `C`: there is `m` such that, for every threshold `t`, compact
`Ω ⊆ G(𝔸)` and `k`, one constant `B` gives
`‖E(i e(x))(z b ω) − E(i e(x))_Q(z b ω)‖ ≤ B δ(b)^{1/2} (1 + R)^m e^{−k s}`. -/
theorem eisensteinConstantTermDecay : EisensteinConstantTermDecayStatement :=
  eisensteinConstantTermDecayReduction
    (eisensteinUnitaryUniformGrowthReduction eisensteinMeromorphicContinuation.{0})
    eisensteinUnitaryExponent

end Langlands.Global

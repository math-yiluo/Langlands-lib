import Langlands.Analysis.Meromorphic.ContinuationPrincipleHolomorphicProof
import Langlands.Global.AdelicEisensteinAnalyticSystemReduction
import Langlands.Global.AdelicEisensteinContinuationReduction
import Langlands.Global.AdelicEisensteinSystemDominationProof
import Langlands.Global.AdelicLocalFinitenessProof

/-! # Meromorphic continuation of adelic Eisenstein series -/

universe u

namespace Langlands.Global

/-- **Bernstein–Lapid, Theorem 2.3 (1), in the Fréchet form of the Corollary of §8.6.** The
Eisenstein series of an automorphic form on `U(𝔸) M(F) \ G(𝔸)` has a meromorphic continuation
to the whole complex parameter space, locally with values in the Fréchet spaces of functions of
uniform moderate growth, and its values on the local holomorphy domains are automorphic forms
on `G(F) \ G(𝔸)`. -/
theorem eisensteinMeromorphicContinuation : EisensteinMeromorphicContinuationStatement.{u} :=
  eisensteinMeromorphicContinuation_of_analyticSystem
    Langlands.Analysis.Meromorphic.meromorphicContinuationHolomorphic
    (eisensteinAnalyticSystem_of_localFiniteness_of_domination uniformGrowthLocalFiniteness
      eisensteinSystemDomination)

end Langlands.Global

import Langlands.Global.AdelicEisensteinAnalyticSystemReduction
import Langlands.Global.AdelicLocalFinitenessProof
import Langlands.Global.AdelicEisensteinSystemDominationProof

/-! # The analytic system characterizing Eisenstein series

Bernstein–Lapid, Proposition of §8.4 with Lemma 8.1 and the Corollary of §8.6, number field
case: the reduction `eisensteinAnalyticSystemReduction` applied to local finiteness of
`Ξ_main` (Theorem 7.2, `uniformGrowthLocalFiniteness`) and to the domination of the
characterizing system by `Ξ_main` (Proposition 8.4 with Lemma 8.1,
`eisensteinSystemDomination`). -/

universe u

namespace Langlands.Global

/-- **The analytic system characterizing Eisenstein series** (Bernstein–Lapid, Proposition of
§8.4 with Lemma 8.1 and the Corollary of §8.6, number field case):
`EisensteinAnalyticSystemStatement` holds. -/
theorem eisensteinAnalyticSystem : EisensteinAnalyticSystemStatement.{u} :=
  eisensteinAnalyticSystemReduction uniformGrowthLocalFiniteness eisensteinSystemDomination

end Langlands.Global

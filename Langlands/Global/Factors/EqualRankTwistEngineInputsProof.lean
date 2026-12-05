import Langlands.Global.Factors.CuspidalPairTwistEngineInputs
import Langlands.Global.RankinSelberg.EqualSemilocalEquationProof

/-! # Functional-equation inputs for determinant twists of equal-rank cuspidal pairs

A proof of `Langlands.Global.CuspidalPairFunctionalEquation.EqualRankTwistEngineInputsStatement`:
the conditional result `equalRankTwistEngineInputs_of_semilocalEquation` applied to the proved
equal-rank semi-local functional equation `RankinSelbergGlobal.equalSemilocalEquation`
(Cogdell 2004, §2.3, Theorem 2.2 and the proof of Theorem 4.1). See the paired Markdown.
-/

universe u uQ

set_option autoImplicit false

namespace Langlands.Global.CuspidalPairFunctionalEquation

/-- **Cogdell 2004, §2.3, Theorem 2.2 and the proof of Theorem 4.1, pp.209–211 and
pp.219–220**: functional-equation inputs for the family of determinant twists of every actual
equal-rank cuspidal pair, by Hecke characters trivial at infinity. -/
theorem equalRankTwistEngineInputs : EqualRankTwistEngineInputsStatement.{u, uQ} :=
  equalRankTwistEngineInputs_of_semilocalEquation
    RankinSelbergGlobal.equalSemilocalEquation

end Langlands.Global.CuspidalPairFunctionalEquation

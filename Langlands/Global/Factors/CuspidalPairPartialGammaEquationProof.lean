import Langlands.Global.Factors.CuspidalPairPartialGammaGlobalReduction
import Langlands.Global.RankinSelberg.UnequalAnalyticProof
import Langlands.Global.RankinSelberg.UnequalUnfoldingProof
import Langlands.Global.RankinSelberg.UnequalEulerFactorizationProof
import Langlands.Global.RankinSelberg.UnequalDualEulerFactorizationProof
import Langlands.Global.RankinSelberg.UnequalSemilocalEquationProof
import Langlands.Global.RankinSelberg.EqualAnalyticProof
import Langlands.Global.RankinSelberg.EqualUnfoldingProof
import Langlands.Global.RankinSelberg.EqualEulerFactorizationProof
import Langlands.Global.RankinSelberg.EqualDualEulerFactorizationProof
import Langlands.Global.RankinSelberg.EqualSemilocalEquationProof

/-! # The partial Rankin–Selberg functional equation of cuspidal pairs

A proof of `Langlands.Global.CuspidalPairPartialGammaEquationStatement` (Cogdell 2004, proof
of Theorem 4.1, printed pp.219–220): the reduction `cuspidalPairPartialGammaGlobalReduction`
applied to the ten theorems of the global Rankin–Selberg theory in unequal and equal ranks
(analytic properties, unfolding, Euler factorization, dual Euler factorization and the
semi-local functional equation). See the paired Markdown.
-/

set_option autoImplicit false

universe u uQ

namespace Langlands.Global

open RankinSelbergGlobal

/-- **Cogdell 2004, proof of Theorem 4.1, pp.219–220**: the partial Rankin–Selberg functional
equation of a pair of cuspidal realizations, with the integral gamma factors of the actual
local components at the exceptional finite places. -/
theorem cuspidalPairPartialGammaEquation :
    CuspidalPairPartialGammaEquationStatement.{u, uQ} :=
  cuspidalPairPartialGammaGlobalReduction UnequalAnalytic.unequalAnalyticStatement_proof
    unequalUnfoldingStatement_proof unequalEulerFactorization unequalDualEulerFactorization
    unequalSemilocalEquation
    EqualAnalytic.equalAnalyticStatement_proof equalUnfoldingStatement_proof
    equalEulerFactorization equalDualEulerFactorization equalSemilocalEquation

end Langlands.Global

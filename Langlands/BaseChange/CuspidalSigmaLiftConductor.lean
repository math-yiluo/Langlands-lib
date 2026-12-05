import Langlands.BaseChange.CuspidalSigmaLiftConductorFromGlobalization
import Langlands.Automorphic.GeneralLinearCuspidalSummandRealizationProof
import Langlands.TraceFormula.GeneralLinearSupercuspidalGlobalizationProof
import Langlands.TraceFormula.CuspidalCyclicBaseChangeLiftAnyDegreeProof
import Langlands.Global.Factors.CuspidalPairGlobalFunctionalEquationProof
import Langlands.BaseChange.SigmaLiftUniqueness

namespace Langlands.BaseChange

open Automorphic.GroupSchemeFunctions Global TraceFormula

universe u v uV uW

/-- The conductor identity for a cuspidal sigma-lift over a characteristic-zero
nonarchimedean local field, from Arthur–Clozel, Chapter 1, Proposition 6.9(ii)
with the trivial rank-one partner. -/
theorem cuspidalSigmaLiftConductor :
    CuspidalSigmaLiftConductorStatement.{u, v, uV, uW} :=
  cuspidalSigmaLiftConductorFromGlobalization.{u, v, uV, uW}
    generalLinearSupercuspidalGlobalization.{0, uV}
    generalLinearCuspidalSummandRealization.{0}
    cuspidalCyclicBaseChangeLiftAnyDegree.{0, 0, 0}
    cuspidalPairGlobalFunctionalEquation.{0, 0}
    sigmaLiftUniqueness.{u, v, uV, uW, 0}

end Langlands.BaseChange

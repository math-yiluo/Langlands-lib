import Langlands.BaseChange.SigmaLiftSelfPairFromGlobalization
import Langlands.BaseChange.SigmaLiftUniqueness
import Langlands.Global.Factors.CuspidalPairPoleFactorizationReduction
import Langlands.Global.RankinSelberg.ArchimedeanFactorizationProof
import Langlands.TraceFormula.CuspidalCyclicBaseChangeLiftAnyDegreeProof
import Langlands.TraceFormula.GeneralLinearDiscreteSeriesGlobalizationOfTwisted

/-!
# Local self-pair Euler identity for discrete-series σ-lifts

Ordinary discrete-series globalization, cyclic cuspidal base change, local lift
uniqueness and the completed pair functional equation give the local identity
for the certified denominators of the actual actions.
-/

namespace Langlands.BaseChange

open Langlands.Global Langlands.TraceFormula

/-- The upper self-pair denominator, evaluated at `X^f`, is the product of
the lower self-pair denominators twisted by the characters trivial on norms. -/
theorem sigmaLiftSelfPairLFactor.{u, v, uV, uW} :
    SigmaLiftSelfPairLFactorStatement.{u, v, uV, uW} :=
  sigmaLiftSelfPairLFactor_of_globalization.{u, v, uV, uW}
    generalLinearDiscreteSeriesGlobalizationOfTwisted.{0, uV, 0}
    cuspidalCyclicBaseChangeLiftAnyDegree.{0, 0, 0}
    sigmaLiftUniqueness.{u, v, uV, uW, 0}
    (cuspidalPairFunctionalEquationFactorization.{0, 0}
      RankinSelbergGlobal.archimedeanFactorization.{0, 0})

end Langlands.BaseChange

import Langlands.Automorphic.Unramified.CuspidalSpectralRigidityTCProof
import Langlands.BaseChange.CyclicGlobalizationWithSplitPlacesTCProof
import Langlands.BaseChange.SigmaLiftGeneratorIndependenceReduction
import Langlands.BaseChange.SigmaLiftUniqueness
import Langlands.TraceFormula.CuspidalCyclicBaseChangeLiftAnyDegreeProof
import Langlands.TraceFormula.GeneralLinearDiscreteSeriesGlobalizationOfTwisted

/-! # Generator independence of local σ-lifts -/

namespace Langlands.BaseChange

open Automorphic.Unramified TraceFormula

/-- A local lift of an essentially square-integrable representation for one cyclic
generator is a lift of the same representation for every cyclic generator. -/
theorem sigmaLiftGeneratorIndependence.{u, v, uV, uW} :
    SigmaLiftGeneratorIndependenceStatement.{u, v, uV, uW} :=
  sigmaLiftGeneratorIndependence_of_globalization_and_uniqueness
    cyclicGlobalizationWithSplitPlacesTC
    generalLinearDiscreteSeriesGlobalizationOfTwisted.{0, uV, 0}
    cuspidalCyclicBaseChangeLiftAnyDegree
    cuspidalSpectralRigidityTC.2.2
    sigmaLiftUniqueness

end Langlands.BaseChange

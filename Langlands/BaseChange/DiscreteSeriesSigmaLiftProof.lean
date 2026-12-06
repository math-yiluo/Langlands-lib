import Langlands.BaseChange.DiscreteSeriesSigmaLiftReduction
import Langlands.BaseChange.EllipticDiscreteTraceSeparationProof
import Langlands.BaseChange.GenericSigmaEllipticDiscreteProof
import Langlands.TraceFormula.CuspidalCyclicBaseChangeLiftAnyDegreeProof
import Langlands.TraceFormula.GeneralLinearDiscreteSeriesGlobalizationOfTwisted

namespace Langlands.BaseChange

open TraceFormula

universe u v uV uW

/-- Every irreducible admissible essentially square-integrable representation of `GL_n(F)`
has a σ-lift to `GL_n(E)`, which is σ-discrete if the original representation is
square-integrable. -/
theorem discreteSeriesSigmaLift : DiscreteSeriesSigmaLiftStatement.{u, v, uV, uW} :=
  discreteSeriesSigmaLift_of_globalization_and_elliptic_criterion.{u, v, uV, uW}
    generalLinearDiscreteSeriesGlobalizationOfTwisted.{0, uV, 0}
    cuspidalCyclicBaseChangeLiftAnyDegree.{0, 0, 0}
    ellipticDiscreteTraceSeparation.{u, u, uV, uV}
    genericSigmaEllipticDiscrete.{u, v, uW}

end Langlands.BaseChange

import Langlands.BaseChange.CyclicInductionGenericUnitaryNonvanishingLiftReduction
import Langlands.BaseChange.CyclicInductionDiscreteSeriesLiftProof
import Langlands.Representation.Classification.LocalFieldUnitaryGenericExhaustionProof
import Langlands.BaseChange.CyclicInductionInducedLift
import Langlands.BaseChange.InducedKappaTwistedCharacterNonvanishing

set_option autoImplicit false

namespace Langlands.BaseChange

universe u v uV uW

/-- A generic unitary representation admits a `κ`-lift whose twisted trace is nonzero
on some regular semisimple test function for each Haar measure. -/
theorem cyclicInductionGenericUnitaryNonvanishingLift :
    CyclicInductionGenericUnitaryNonvanishingLiftStatement.{u, v, uV, uW} :=
  cyclicInductionGenericUnitaryNonvanishingLift_of_inputs.{u, v, uV, uW}
    cyclicInductionDiscreteSeriesLift.{u, v, uV, max v uW}
    cyclicInductionInducedLift.{u, v, uV, max v uW}
    inducedKappaTwistedCharacterNonvanishing.{u, uV}
    Classification.localFieldUnitaryGenericExhaustion.{v, uW}

end Langlands.BaseChange

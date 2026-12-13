import Langlands.BaseChange.CyclicInductionDiscreteSeriesFibreTraceFromFundamentalLemma
import Langlands.BaseChange.CyclicInductionFundamentalLemma

/-! # The trace identity on the Hecke fibre of a globalized discrete series -/

namespace Langlands.BaseChange

universe u v uW

/-- The ordinary and twisted trace sums on the selected Hecke fibres have a common
sum for every regular matching pair at the distinguished place. -/
theorem cyclicInductionDiscreteSeriesFibreTraceIdentity :
    CyclicInductionDiscreteSeriesFibreTraceIdentityStatement.{u, v, uW} :=
  cyclicInductionDiscreteSeriesFibreTraceFromFundamentalLemma.{u, v, uW}
    cyclicInductionFundamentalLemma.{0, 0}

end Langlands.BaseChange

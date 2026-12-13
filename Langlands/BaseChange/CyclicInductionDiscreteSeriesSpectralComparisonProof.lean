import Langlands.BaseChange.CyclicInductionDiscreteSeriesSpectralComparisonReduction
import Langlands.BaseChange.CyclicInductionDiscreteSeriesFibreTraceFromFundamentalLemma
import Langlands.BaseChange.CyclicInductionFundamentalLemma

namespace Langlands.BaseChange

universe u v uV uW

/-- The Galois-averaged trace identity at a globalizing place for a discrete series
representation, in the form of Henniart–Herb §§8.2–8.11 allowing a vanishing sum. -/
theorem cyclicInductionDiscreteSeriesSpectralComparison :
    CyclicInductionDiscreteSeriesSpectralComparisonStatement.{u, v, uV, uW} :=
  cyclicInductionDiscreteSeriesSpectralComparisonReduction.{u, v, uV, uW}
    (cyclicInductionDiscreteSeriesFibreTraceFromFundamentalLemma.{u, v, uW}
      cyclicInductionFundamentalLemma.{0, 0})

end Langlands.BaseChange

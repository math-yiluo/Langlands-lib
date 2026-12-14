import Langlands.BaseChange.CyclicInductionDiscreteSeriesLiftReduction
import Langlands.BaseChange.CyclicInductionDiscreteSeriesTraceNonvanishing
import Langlands.BaseChange.CyclicInductionRegularTransferProof
import Langlands.BaseChange.CyclicInductionDiscreteSeriesGlobalComparisonReduction
import Langlands.BaseChange.CyclicInductionDiscreteSeriesSpectralComparisonProof
import Langlands.BaseChange.CyclicInductionGaloisTraceInvariance

namespace Langlands.BaseChange

universe u v uV uW

/-- Henniart–Herb, Theorem 8.1(A)(i). A discrete series over the cyclic extension
has an irreducible, admissible, unitarizable generic κ-lift over the base field. -/
theorem cyclicInductionDiscreteSeriesLift :
    CyclicInductionDiscreteSeriesLiftStatement.{u, v, uV, uW} :=
  cyclicInductionDiscreteSeriesLiftFromGlobalComparison
    (cyclicInductionDiscreteSeriesGlobalComparisonFromSpectral
      cyclicInductionDiscreteSeriesSpectralComparison
      cyclicInductionGaloisTraceInvariance cyclicInductionDiscreteSeriesTraceNonvanishing)
    cyclicInductionDiscreteSeriesTraceNonvanishing cyclicInductionRegularTransfer

end Langlands.BaseChange

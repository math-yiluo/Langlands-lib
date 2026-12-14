import Langlands.BaseChange.CyclicInductionDiscreteSeriesGlobalComparisonReduction
import Langlands.BaseChange.CyclicInductionDiscreteSeriesSpectralComparisonProof
import Langlands.BaseChange.CyclicInductionGaloisTraceInvariance
import Langlands.BaseChange.CyclicInductionDiscreteSeriesTraceNonvanishing

/-!
# The trace identity of a discrete series at a globalizing place

This module proves `CyclicInductionDiscreteSeriesGlobalComparisonStatement`
(Henniart–Herb 1995, §§8.2–8.11 with Lemma 8.13) by applying the reduction
`cyclicInductionDiscreteSeriesGlobalComparisonFromSpectral` to the proofs of its three
premises.
-/

namespace Langlands.BaseChange

/-- The trace identity for a discrete series at a globalizing place, with one choice
of representation, intertwiner and scalar for all pairs of Haar measures. -/
theorem cyclicInductionDiscreteSeriesGlobalComparison.{u, v, uV, uW} :
    CyclicInductionDiscreteSeriesGlobalComparisonStatement.{u, v, uV, uW} :=
  cyclicInductionDiscreteSeriesGlobalComparisonFromSpectral
    cyclicInductionDiscreteSeriesSpectralComparison
    cyclicInductionGaloisTraceInvariance cyclicInductionDiscreteSeriesTraceNonvanishing

end Langlands.BaseChange

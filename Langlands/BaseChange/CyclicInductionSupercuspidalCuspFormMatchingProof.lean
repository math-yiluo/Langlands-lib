import Langlands.BaseChange.CyclicInductionSupercuspidalCuspFormMatchingReduction
import Langlands.BaseChange.CyclicInductionKappaLiftSupercuspidalProof

/-!
# Matching cusp forms for cyclic induction of a supercuspidal representation

The spectral comparison supplies a lift of the square-integrable twist used in the
coefficient construction. Triviality of the Galois stabilizer makes it supercuspidal.
-/

namespace Langlands.BaseChange

universe u v uW

/-- Matching cusp forms with a common nonzero trace on the Galois conjugates of the
given irreducible supercuspidal representation with trivial Galois stabilizer. -/
theorem cyclicInductionSupercuspidalCuspFormMatching :
    CyclicInductionSupercuspidalCuspFormMatchingStatement.{u, v, uW} :=
  have hSpectral :=
    cyclicInductionDiscreteSeriesSpectralComparisonReduction.{u, v, uW, uW}
      (cyclicInductionDiscreteSeriesFibreTraceFromFundamentalLemma.{u, v, uW}
        cyclicInductionFundamentalLemma.{0, 0})
  have hNonvan := cyclicInductionDiscreteSeriesTraceNonvanishing.{u, v, uW}
  have hComparison :=
    cyclicInductionDiscreteSeriesGlobalComparisonFromSpectral.{u, v, uW, uW}
      hSpectral cyclicInductionGaloisTraceInvariance.{u, v, uW} hNonvan
  have hLift :=
    cyclicInductionDiscreteSeriesLiftFromGlobalComparison.{u, v, uW, uW}
      hComparison hNonvan cyclicInductionRegularTransfer.{u, v}
  cyclicInductionSupercuspidalCuspFormMatchingFromLift.{u, v, uW, uW}
    hLift cyclicInductionKappaLiftSupercuspidal.{u, v, uW, uW}

end Langlands.BaseChange

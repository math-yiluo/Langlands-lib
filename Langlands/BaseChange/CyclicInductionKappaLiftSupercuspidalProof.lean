import Langlands.BaseChange.CyclicInductionKappaLiftSupercuspidalReduction
import Langlands.BaseChange.CyclicInductionKappaLiftSelfPairLFactorGlobalizationReduction
import Langlands.BaseChange.CyclicInductionDiscreteSeriesWeakInductionGlobalizationProof
import Langlands.BaseChange.CyclicInductionDiscreteSeriesLiftReduction
import Langlands.BaseChange.CyclicInductionDiscreteSeriesGlobalComparisonReduction
import Langlands.BaseChange.CyclicInductionDiscreteSeriesSpectralComparisonReduction
import Langlands.BaseChange.CyclicInductionGaloisTraceInvariance
import Langlands.BaseChange.CyclicInductionDiscreteSeriesTraceNonvanishing
import Langlands.BaseChange.CyclicInductionRegularTransferProof
import Langlands.BaseChange.CyclicInductionDiscreteSeriesTemperedEllipticReduction
import Langlands.BaseChange.CyclicInductionKappaLiftEllipticProof
import Langlands.BaseChange.CyclicInductionKappaEllipticGenericTemperedProof
import Langlands.Representation.RankinSelberg.LocalFieldSupercuspidalPairPolesProof
import Langlands.Representation.RankinSelberg.LocalFieldTemperedSelfPairSupercuspidalityProof

/-!
# Supercuspidality of κ-lifts for a trivial Galois stabilizer

The fibre trace identity gives the spectral comparison used for lift existence.
Ellipticity then gives temperedness independently of the self-pair identity.
-/

namespace Langlands.BaseChange

universe u v uV uW

/-- Henniart–Herb, Proposition 5.5 with `d₁ = 1`. Every irreducible admissible `κ`-lift
of an irreducible supercuspidal representation with trivial Galois stabilizer is
supercuspidal. -/
theorem cyclicInductionKappaLiftSupercuspidal :
    CyclicInductionKappaLiftSupercuspidalStatement.{u, v, uV, uW} :=
  have hSpectral : CyclicInductionDiscreteSeriesSpectralComparisonStatement.{u, v, uV, uW} :=
    cyclicInductionDiscreteSeriesSpectralComparisonReduction.{u, v, uV, uW}
      (cyclicInductionDiscreteSeriesFibreTraceFromFundamentalLemma.{u, v, uW}
        cyclicInductionFundamentalLemma.{0, 0})
  have hNonvan := cyclicInductionDiscreteSeriesTraceNonvanishing.{u, v, uW}
  have hLift : CyclicInductionDiscreteSeriesLiftStatement.{u, v, uV, uW} :=
    cyclicInductionDiscreteSeriesLiftFromGlobalComparison.{u, v, uV, uW}
      (cyclicInductionDiscreteSeriesGlobalComparisonFromSpectral.{u, v, uV, uW}
        hSpectral cyclicInductionGaloisTraceInvariance.{u, v, uW} hNonvan)
      hNonvan cyclicInductionRegularTransfer.{u, v}
  have hTemp : CyclicInductionDiscreteSeriesTemperedStatement.{u, v, uV, uW} :=
    cyclicInductionDiscreteSeriesTempered_of_elliptic.{u, v, uV, uW} hLift
      cyclicInductionKappaLiftElliptic.{u, v, uV, uW}
      cyclicInductionKappaEllipticGenericTempered.{u, v, uV}
  cyclicInductionKappaLiftSupercuspidal_of_inputs.{u, v, uV, uW} hTemp
    (cyclicInductionKappaLiftSelfPairLFactor_of_globalization.{u, v, uV, uW}
      cyclicInductionDiscreteSeriesWeakInductionGlobalization.{u, v, uV, uW} hTemp)
    RankinSelberg.localFieldTemperedSelfPairSupercuspidality.{u, uV}
    RankinSelberg.localFieldSupercuspidalPairPoles.{v, uW, uW}

end Langlands.BaseChange

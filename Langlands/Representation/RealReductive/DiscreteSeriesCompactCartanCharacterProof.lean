import Langlands.Representation.RealReductive.DiscreteSeriesCompactCartanCharacterReductionProof
import Langlands.Representation.RealReductive.DiscreteSeriesRegularCharacterProof
import Langlands.Representation.RealReductive.DiscreteSeriesParametrizationReductionProof
import Langlands.Representation.RealReductive.CompactCentreDerivedProductProof
import Langlands.Representation.RealReductive.CompactCartanExponentialProof
import Langlands.Representation.RealReductive.SemisimpleDiscreteSeriesParametrizationReductionProof
import Langlands.Representation.RealReductive.CompactCartanIntegralCoverProof
import Langlands.Representation.RealReductive.BlattnerModelDescentProof
import Langlands.Representation.RealReductive.StrictCoinvariantSquareIntegrabilityProof
import Langlands.Representation.RealReductive.CompactCartanFormulaOrbitProof
import Langlands.Representation.RealReductive.DiscreteCoefficientCuspidality
import Langlands.Representation.RealReductive.DiscreteEllipticOrthogonalityProof
import Langlands.Representation.RealReductive.BlattnerCartanTraceProof
import Langlands.Representation.RealReductive.CuspidalRegularMomentReductionProof
import Langlands.Representation.RealReductive.CuspidalIdentityLimit
import Langlands.Representation.RealReductive.IntegralBlattnerConstructionReductionProof
import Langlands.Representation.RealReductive.CompactCartanFundamentalSeriesProof
import Langlands.Representation.RealReductive.UnitaryCoinvariantBoundProof
import Langlands.Representation.RealReductive.JacquetWeightTranslationProof

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

/-- Harish-Chandra's compact Cartan character formula for a discrete series modulo the
split component, with the same parameter on the restricted Harish-Chandra module. -/
theorem discreteSeriesCompactCartanCharacter
    {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] :
    DiscreteSeriesCompactCartanCharacterStatement.{u, v, w} R :=
  discreteSeriesCompactCartanCharacterReduction 𝔸 G R
    (discreteSeriesParametrizationReduction R
      (fun h => compactCentreDerivedProduct (R.zeroReductive h))
      (fun h => compactCartanExponential (R.zeroReductive h)) compactCartanExponential
      (fun D => semisimpleDiscreteSeriesParametrizationReduction D
        (integralBlattnerConstructionReduction compactCartanFundamentalSeries
          unitaryCoinvariantBound jacquetWeightTranslation)
        (compactCartanIntegralCover D) (blattnerModelDescent D)
        (strictCoinvariantSquareIntegrability D) (blattnerCartanTrace D)
        (compactCartanFormulaOrbit D) (discreteCoefficientCuspidality D)
        (cuspidalRegularMomentReduction D (cuspidalIdentityLimit D))
        (discreteEllipticOrthogonality D)
        (fun {_ _} => discreteSeriesRegularCharacter D)))

end Langlands.RealReductive

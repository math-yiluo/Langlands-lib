import Langlands.Representation.RealReductive.BlattnerModelDescentProof
import Langlands.Representation.RealReductive.BlattnerCartanTraceProof
import Langlands.Representation.RealReductive.CompactCartanFundamentalSeriesProof
import Langlands.Representation.RealReductive.CompactCartanIntegralCoverProof
import Langlands.Representation.RealReductive.CuspidalIdentityLimit
import Langlands.Representation.RealReductive.DiscreteCoefficientCuspidality
import Langlands.Representation.RealReductive.CompactCartanFormulaOrbitProof
import Langlands.Representation.RealReductive.CuspidalRegularMomentReductionProof
import Langlands.Representation.RealReductive.DiscreteEllipticOrthogonalityProof
import Langlands.Representation.RealReductive.DiscreteSeriesRegularCharacterProof
import Langlands.Representation.RealReductive.IntegralBlattnerConstructionReductionProof
import Langlands.Representation.RealReductive.JacquetWeightTranslationProof
import Langlands.Representation.RealReductive.SemisimpleDiscreteSeriesParametrizationReductionProof
import Langlands.Representation.RealReductive.StrictCoinvariantSquareIntegrabilityProof
import Langlands.Representation.RealReductive.UnitaryCoinvariantBoundProof

set_option autoImplicit false
namespace Langlands.RealReductive

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

theorem semisimpleDiscreteSeriesParametrization :
    SemisimpleDiscreteSeriesParametrizationStatement.{u,v,w} R :=
  semisimpleDiscreteSeriesParametrizationReduction R
    (integralBlattnerConstructionReduction compactCartanFundamentalSeries
      unitaryCoinvariantBound jacquetWeightTranslation)
    (compactCartanIntegralCover R) (blattnerModelDescent R) (strictCoinvariantSquareIntegrability R)
    (blattnerCartanTrace R) (compactCartanFormulaOrbit R) (discreteCoefficientCuspidality R)
    (cuspidalRegularMomentReduction R (cuspidalIdentityLimit R))
    (discreteEllipticOrthogonality R) (discreteSeriesRegularCharacter R)

end Langlands.RealReductive

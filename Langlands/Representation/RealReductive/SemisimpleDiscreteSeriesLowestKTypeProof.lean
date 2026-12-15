import Langlands.Representation.RealReductive.SemisimpleDiscreteSeriesLowestKTypeReductionProof
import Langlands.Representation.RealReductive.IntegralBlattnerConstructionProof
import Langlands.Representation.RealReductive.CompactCartanIntegralCoverProof
import Langlands.Representation.RealReductive.BlattnerModelDescentProof
import Langlands.Representation.RealReductive.StrictCoinvariantSquareIntegrabilityProof
import Langlands.Representation.RealReductive.BlattnerBottomWeightProof
import Langlands.Representation.RealReductive.BlattnerCartanTraceProof
import Langlands.Representation.RealReductive.CompactCartanFormulaOrbitProof
import Langlands.Representation.RealReductive.DiscreteEllipticOrthogonalityProof
import Langlands.Representation.RealReductive.DiscreteSeriesRegularCharacterProof

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

/-- The lowest compact type of a labelled discrete series on a connected semisimple
linear group with finite centre occurs once. Every occurring highest weight differs
from it by a sum of positive roots for the given parameter. -/
theorem semisimpleDiscreteSeriesLowestKType
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) : SemisimpleDiscreteSeriesLowestKTypeStatement.{u,v,w} R :=
  semisimpleDiscreteSeriesLowestKTypeReduction R
    integralBlattnerConstruction (compactCartanIntegralCover R) (blattnerModelDescent R)
    (strictCoinvariantSquareIntegrability R) (blattnerBottomWeight R) (blattnerCartanTrace R)
    (compactCartanFormulaOrbit R) (discreteEllipticOrthogonality R)
    (discreteSeriesRegularCharacter R)

end Langlands.RealReductive

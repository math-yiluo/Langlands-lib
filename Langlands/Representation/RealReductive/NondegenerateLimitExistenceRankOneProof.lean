import Langlands.Representation.RealReductive.StrictRegularSeedFromBlattner
import Langlands.Representation.RealReductive.CompactCartanIntegralCoverProof
import Langlands.Representation.RealReductive.BlattnerCartanTraceProof
import Langlands.Representation.RealReductive.IntegralBlattnerConstructionReductionProof
import Langlands.Representation.RealReductive.CompactCartanFundamentalSeriesProof
import Langlands.Representation.RealReductive.UnitaryCoinvariantBoundProof
import Langlands.Representation.RealReductive.JacquetWeightTranslationProof

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

/-- In split rank at most one, a prescribed nondegenerate singular parameter
for a connected group admits an irreducible unitary limit of discrete series. -/
theorem nondegenerateLimitExistenceRankOne
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) :
    NondegenerateLimitExistenceRankOneStatement.{u,v,w} R :=
  R.nondegenerateLimitExistenceRankOne_of_blattner
    (integralBlattnerConstructionReduction compactCartanFundamentalSeries
      unitaryCoinvariantBound jacquetWeightTranslation)
    (compactCartanIntegralCover R) (blattnerCartanTrace R)

end Langlands.RealReductive

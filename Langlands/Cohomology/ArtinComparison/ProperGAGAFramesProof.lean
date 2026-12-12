import Langlands.Cohomology.ArtinComparison.ProperGAGAFramesReduction
import Langlands.Cohomology.ArtinComparison.ProperLocallyFreeAlgebraizationProof

/-! # Algebraic frame atlases on smooth proper complex schemes -/

namespace Langlands.Cohomology.ArtinComparison

/-- Every finite locally free analytic algebra on a smooth proper complex scheme admits
holomorphic frames on an affine open cover with regular transition matrices. -/
theorem properAnalyticAlgebraFrameAtlas : ProperAnalyticAlgebraFrameAtlasStatement :=
  properAnalyticAlgebraFrameAtlasReduction properAnalyticLocallyFreeAlgebraization

end Langlands.Cohomology.ArtinComparison

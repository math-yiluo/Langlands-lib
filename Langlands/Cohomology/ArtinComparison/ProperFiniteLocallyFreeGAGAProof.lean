import Langlands.Cohomology.ArtinComparison.ProperCocycleSectionsProof
import Langlands.Cohomology.ArtinComparison.ProperGAGAFramesReduction
import Langlands.Cohomology.ArtinComparison.ProperGAGAProof
import Langlands.Cohomology.ArtinComparison.ProperLocallyFreeAlgebraizationReduction
import Langlands.Cohomology.ArtinComparison.ProperLocallyFreeHomAlgebraizationProof
import Langlands.Cohomology.ArtinComparison.ProperLocallyFreeQuotientProof

namespace Langlands.Cohomology.ArtinComparison

/-- Proper GAGA for finite locally free analytic algebras, with section and fibre
comparisons after pullback to algebraic opens. -/
theorem properFiniteLocallyFreeGAGA : ProperFiniteLocallyFreeGAGAStatement :=
  properFiniteLocallyFreeGAGA_of_frames
    (properAnalyticAlgebraFrameAtlasReduction
      (properAnalyticLocallyFreeAlgebraizationReduction
        properAnalyticLocallyFreeQuotient properAnalyticLocallyFreeHomAlgebraization))
    properAlgebraicCocycleSections

end Langlands.Cohomology.ArtinComparison

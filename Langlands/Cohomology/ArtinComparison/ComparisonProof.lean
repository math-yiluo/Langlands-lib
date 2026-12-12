import Langlands.Cohomology.ArtinComparison.LocalSystemRows
import Langlands.Cohomology.ArtinComparison.LocalSystemRowsProof
import Langlands.Cohomology.ArtinComparison.ElementaryFibrationProof
import Langlands.Cohomology.ArtinComparison.NormalCrossingsBoundedExtensionProof
import Langlands.Cohomology.ArtinComparison.BoundedCoveringAlgebraization
import Langlands.Cohomology.ArtinComparison.ProperGAGAProof
import Langlands.Cohomology.ArtinComparison.ProperGAGAFramesReduction
import Langlands.Cohomology.ArtinComparison.ProperCocycleSectionsProof
import Langlands.Cohomology.ArtinComparison.ProperLocallyFreeAlgebraizationReduction
import Langlands.Cohomology.ArtinComparison.ProperLocallyFreeHomAlgebraizationProof
import Langlands.Cohomology.ArtinComparison.ProperLocallyFreeQuotientProof
import Langlands.AlgebraicGeometry.SmoothAffineNormalCrossingsCompactificationProof

/-! # Artin's comparison theorem for smooth complex schemes -/

namespace Langlands.Cohomology.ArtinComparison

/-- Étale cohomology is naturally isomorphic to the ordinary cohomology of the classical
inverse image for finite locally constant étale module sheaves on smooth finite type
complex schemes. -/
theorem artinCohomologyComparison : ArtinCohomologyComparisonStatement :=
  artinCohomologyComparison_of_localSystemInputs
    ⟨artinElementaryFibrationNeighborhood, artinElementaryFibrationLocalSystemRows,
      affineRiemannExistence_of_normalCrossings
        Langlands.AlgebraicGeometry.smoothAffineNormalCrossingsCompactification
        (normalCrossingsComplementRiemannExistence_of_boundedFunctions
          normalCrossingsLocallyFreeBoundedFunctions
          (locallyFreeBoundedFunctionsAlgebraization_of_properGAGA
            (properFiniteLocallyFreeGAGA_of_frames
              (properAnalyticAlgebraFrameAtlasReduction
                (properAnalyticLocallyFreeAlgebraizationReduction properAnalyticLocallyFreeQuotient
                  properAnalyticLocallyFreeHomAlgebraization))
              properAlgebraicCocycleSections)))⟩

end Langlands.Cohomology.ArtinComparison

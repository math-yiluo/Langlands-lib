import Langlands.AlgebraicGeometry.SmoothAffineNormalCrossingsCompactificationProof
import Langlands.Cohomology.ArtinComparison.BoundedCoveringAlgebraization
import Langlands.Cohomology.ArtinComparison.NormalCrossingsBoundedExtensionProof
import Langlands.Cohomology.ArtinComparison.ProperFiniteLocallyFreeGAGAProof

namespace Langlands.Cohomology.ArtinComparison

/-- Every surjective covering with finite fibres of the complex points of a smooth
affine complex scheme comes from a finite étale scheme over that base. -/
theorem affineRiemannExistence : AffineRiemannExistenceStatement :=
  affineRiemannExistence_of_normalCrossings
    Langlands.AlgebraicGeometry.smoothAffineNormalCrossingsCompactification
    (normalCrossingsComplementRiemannExistence_of_boundedFunctions
      normalCrossingsLocallyFreeBoundedFunctions
      (locallyFreeBoundedFunctionsAlgebraization_of_properGAGA properFiniteLocallyFreeGAGA))

end Langlands.Cohomology.ArtinComparison

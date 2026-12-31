import Langlands.Endoscopy.Weighted.FacetToralDetectionReduction
import Langlands.Endoscopy.Weighted.FacetToralComponentsProof
import Langlands.Endoscopy.Weighted.FacetRootDepthRelationsProof
import Langlands.Endoscopy.Weighted.FacetRootDepthSumProof

/-! # Detecting an apartment from the integral toral lattice -/

namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u

/-- Toral containment at depth zero recognizes a geometric translate of the
filtration as an apartment filtration at every rational depth. -/
theorem facetToralDetection : FacetToralDetectionStatement.{i,x,y,r,u} :=
  facetToralDetectionReduction facetToralComponents facetRootDepthRelations facetRootDepthSum

end Langlands.Endoscopy.Weighted.Facet

import Langlands.Endoscopy.Weighted.FacetGeometricResidualSplitRankProof

/-! # Bounding the residual split rank by the rank of the invariant directions -/

namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u

/-- For a grading descending a standard geometric grading, the invariant directions
bound the residual split rank under the maximal split torus hypothesis. -/
theorem geometricSplitRank : GeometricSplitRankStatement.{i,x,y,r,u} :=
  geometricSplitRank_of_residual geometricResidualSplitRank

end Langlands.Endoscopy.Weighted.Facet

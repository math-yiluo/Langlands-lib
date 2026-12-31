import Langlands.Endoscopy.Weighted.FacetGeometricResidualModelProof

/-! # Residual split rank for a descended standard geometric grading -/

namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u

/-- The split rank of the identity component of the descended fixed group
is at most the split rank of the chart group over the local field. -/
theorem geometricResidualSplitRank : GeometricResidualSplitRankStatement.{i,x,y,r,u} :=
  geometricResidualSplitRank_of_model geometricResidualModel

end Langlands.Endoscopy.Weighted.Facet

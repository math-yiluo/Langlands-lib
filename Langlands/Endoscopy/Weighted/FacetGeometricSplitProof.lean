import Langlands.Endoscopy.Weighted.FacetGeometricInvariantTorusProof
import Langlands.Endoscopy.Weighted.FacetGeometricResidualSplitRankProof

/-! # The split clause for the geometric descent model -/

namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u

/-- Under the chart hypotheses, a grading descending a standard geometric grading
admits a maximal split torus with the prescribed weight conditions. -/
theorem geometricSplit : GeometricSplitStatement.{i,x,y,r,u} :=
  geometricSplit_of_pieces geometricInvariantTorus
    (geometricSplitRank_of_residual geometricResidualSplitRank)

end Langlands.Endoscopy.Weighted.Facet

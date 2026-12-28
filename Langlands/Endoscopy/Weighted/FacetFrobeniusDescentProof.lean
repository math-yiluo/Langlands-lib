import Langlands.Endoscopy.Weighted.FacetFrobeniusFormProof
import Langlands.Endoscopy.Weighted.FacetFrobeniusActionProof
import Langlands.Endoscopy.Weighted.FacetFrobeniusGradeProof

/-! # Frobenius descent of geometric cyclic gradings to residual gradings -/

namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u

/-- Every geometric cyclic grading under the one-chart hypotheses descends
to a residual grading over the residue field. -/
theorem geometricDescent : GeometricDescentStatement.{i,x,y,r,u} :=
  geometricDescent_of_frobenius frobeniusForm frobeniusAction frobeniusGradeStatement

end Langlands.Endoscopy.Weighted.Facet

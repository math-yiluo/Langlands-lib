import Langlands.Endoscopy.Weighted.FacetCoordinatesProof
import Langlands.Endoscopy.Weighted.FacetFixedGradeProof
import Langlands.Endoscopy.Weighted.FacetLiftGradeProof
import Langlands.Endoscopy.Weighted.FacetFiniteGradeProof

/-! # Rational descent to the common Lie grade: proof -/

namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u

/-- Tame coordinates exist, and their leading image at every admissible rational position
and rational depth is the finite common grade. -/
theorem descent : DescentStatement.{i,x,y,r,u} :=
  descent_of_pieces coordinatesStatement fixedGrade liftGradeStatement finiteGrade

end Langlands.Endoscopy.Weighted.Facet

import Langlands.Endoscopy.Weighted.FacetOriginDescent
import Langlands.Endoscopy.Weighted.FacetOriginParametersProof

namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u

/-- Every point fixed by the grading and twisted Frobenius lifts to the full fixer. -/
theorem originSurjective : OriginSurjectiveStatement.{i,x,y,r,u} :=
  originSurjective_of_parameters OriginFibre.tameParametersStatement

end Langlands.Endoscopy.Weighted.Facet

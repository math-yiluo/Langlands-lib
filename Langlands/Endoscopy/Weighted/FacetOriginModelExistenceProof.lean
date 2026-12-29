import Langlands.Endoscopy.Weighted.FacetOriginLiftsProof
import Langlands.Endoscopy.Weighted.SeparableLatticeStabilizerProof

/-! # Existence of integral models at the origin -/

namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u

/-- Charts normalized by the same words admit an integral model at the origin
with the specified split reduction in good characteristic. -/
theorem originModelExistence : OriginModelExistenceStatement.{i,x,y,r,u} :=
  originModelExistence_of_lifts originLiftExistence separableLatticeStabilizer

end Langlands.Endoscopy.Weighted.Facet

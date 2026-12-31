import Langlands.Endoscopy.Weighted.FacetAlcoveIndex
import Langlands.Endoscopy.Weighted.FacetIwahoriIndexReduction
import Langlands.Endoscopy.Weighted.FacetWallGrade

/-! # Index of a lifted Iwahori double coset -/

namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u w

/-- The number of left cosets in the full Iwahori double coset of a
lift is the product of the parameters of the separating walls. -/
theorem iwahoriIndex : IwahoriIndexStatement.{i,x,y,r,u,w} :=
  iwahoriIndex_of_alcoveIndex alcoveIndex Iwahori.wallProduct

end Langlands.Endoscopy.Weighted.Facet

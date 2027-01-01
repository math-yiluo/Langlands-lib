import Langlands.Endoscopy.Weighted.FacetSubgroupApartmentProof
import Langlands.Endoscopy.Weighted.FacetSubgroupCarryReduction

/-! # A rational subgroup element carries the position into the changed chart -/

namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u

/-- The rational apartment move with its required character displacements. -/
theorem facetSubgroupCarry : FacetSubgroupCarryStatement.{i,x,y,r,u} :=
  facetSubgroupCarryReduction facetSubgroupApartment

end Langlands.Endoscopy.Weighted.Facet

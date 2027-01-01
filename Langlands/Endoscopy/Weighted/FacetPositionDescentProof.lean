import Langlands.Endoscopy.Weighted.FacetPositionDescentReduction
import Langlands.Endoscopy.Weighted.FacetSubgroupCarryProof
import Langlands.Endoscopy.Weighted.FacetTameRepresentativeProof

namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u

/-- A rational subgroup element carries the translate to an admissible point
of the changed chart with the prescribed character displacements. -/
theorem facetPositionDescent : FacetPositionDescentStatement.{i,x,y,r,u} :=
  facetPositionDescentReduction facetSubgroupCarry facetTameRepresentative

end Langlands.Endoscopy.Weighted.Facet

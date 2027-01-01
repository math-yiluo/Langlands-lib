import Langlands.Endoscopy.Weighted.LeadingPositionsReductionProof
import Langlands.Endoscopy.Weighted.FacetAcrossProof
import Langlands.Endoscopy.Weighted.FacetPositionDescentReduction
import Langlands.Endoscopy.Weighted.FacetSubgroupCarryProof
import Langlands.Endoscopy.Weighted.FacetTameRepresentativeProof

/-! # Common position lists for the leading centralizer -/

namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u u'

/-- The two lattice supports admit finite position lists with the same
admissible positions and the same maps on the centralizer grades. -/
theorem leadingPositionsStatement : LeadingPositionsStatement.{i,x,y,r,u,u'} :=
  LeadingPositions.leadingPositions_of_inputs
    (facetPositionDescentReduction facetSubgroupCarry facetTameRepresentative)
    (facetPositionDescentReduction facetSubgroupCarry facetTameRepresentative)
    facetAcross facetAcross

end Langlands.Endoscopy.Weighted.Facet

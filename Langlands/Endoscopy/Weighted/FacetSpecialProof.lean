import Langlands.Endoscopy.Weighted.FacetSimpleJumpsSpecial
import Langlands.Endoscopy.Weighted.FacetJumpReflectionProof
import Langlands.Endoscopy.Weighted.FacetKPLatticeProof

/-! # A common tame special position and the two full fixer models -/

namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u u'

/-- Choose one admissible position with special bases for both charts. -/
theorem facetSpecial : FacetSpecialStatement.{i,x,y,r,u,u'} :=
  facetSpecial_of_simpleJumps
    (simpleJumpsSpecial_of_jumpReflection Chart.exists_reflection_of_jump facetKPLattice)
    (simpleJumpsSpecial_of_jumpReflection Chart.exists_reflection_of_jump facetKPLattice)

end Langlands.Endoscopy.Weighted.Facet

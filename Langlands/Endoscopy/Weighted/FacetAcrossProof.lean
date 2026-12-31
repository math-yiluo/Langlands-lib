import Langlands.Endoscopy.Weighted.FacetPairedMoveProof

/-! # A common pullback on the Lie grade of paired apartments -/

namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u u'

/-- Rational moves in the two fields induce the same additive equivalence
from the grade of the conjugate charts to the grade of the original charts. -/
theorem facetAcross : FacetAcrossStatement.{i,x,y,r,u,u'} :=
  facetAcross_of_pairedMove facetPairedMove

end Langlands.Endoscopy.Weighted.Facet

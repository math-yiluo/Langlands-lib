import Langlands.Endoscopy.Weighted.FacetMotionPaired
import Langlands.Endoscopy.Weighted.FacetPairedMoveAllProof

/-! # Rational motion with common Lie grade isomorphisms -/

namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u u'

/-- Matching charts realize a rational move with the same action in every Lie grade. -/
theorem facetMotion : FacetMotionStatement.{i,x,y,r,u,u'} :=
  facetMotion_of_pairedMoveAll facetPairedMoveAll

end Langlands.Endoscopy.Weighted.Facet

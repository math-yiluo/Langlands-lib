import Langlands.Endoscopy.Weighted.FacetNonTameReduction
import Langlands.Endoscopy.Weighted.FacetOriginModelExistenceProof
import Langlands.Endoscopy.Weighted.FacetSplitModelProof
import Langlands.Endoscopy.Weighted.FacetSplitSubsystemProof

/-! # Full fixer support on Lie grades -/

namespace Langlands.Endoscopy.Weighted.Facet

open Wild

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

/-- The support relation is read from a single element of the split residue group. -/
theorem nonTameSupport : NonTameSupportStatement.{i,x,y,r,u} := by
  intro D W R k _ _ F _ _ _ _ A B P C w t v N hp hr hC ht _ f g hg
  obtain ⟨S, hS, -⟩ := splitModelGood_of_pieces splitWordModel splitSubsystem splitChartRank hp hr hC
  obtain ⟨M⟩ := originModelExistence hp hr hC S hS
  obtain ⟨h, hh⟩ := C.exists_valuationShift v
  obtain ⟨u, hu⟩ := exists_represents hh M hg
  have hc := hu.preserves hh ht
  exact ⟨edge v (action S u), compatible S u hp hr hc, hu.source hh hc f⟩

end Langlands.Endoscopy.Weighted.Facet

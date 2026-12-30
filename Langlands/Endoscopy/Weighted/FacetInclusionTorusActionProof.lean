import Langlands.Endoscopy.Weighted.FacetInclusionTorusAction
import Langlands.Endoscopy.Weighted.FacetInclusionTorusReduction
import Langlands.Endoscopy.Weighted.FacetSplitToralCentralizer
import Langlands.Endoscopy.Weighted.FacetValuationShiftGrades
import Langlands.Endoscopy.Weighted.FacetOriginModelExistenceProof
import Langlands.Endoscopy.Weighted.FacetSplitModelProof
import Langlands.Endoscopy.Weighted.FacetSplitSubsystemProof

/-! # A torus representative for the action on enclosing grades -/

namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 140000

/-- Shift the enclosing fixer to an origin model. Its reduction fixes the
toral grades, hence lies in the split torus. A rational torus lift has the
same action on all grades. -/
theorem inclusionTorusAction : InclusionTorusActionStatement.{i,x,y,r,u,w} := by
  intro D I R R₀ S k _ _ F _ _ _ _ A B P V _ _ _ e W t t₀ v₀ v N
    hp hr _ _ _ _ _ hv Y Y₀ Z Z₀ U U₀ i y hy
  obtain ⟨L, hL, -⟩ := splitModelGood_of_pieces splitWordModel splitSubsystem splitChartRank
    hp hr Y₀.words
  obtain ⟨M⟩ := originModelExistence hp hr Y₀.words L hL
  obtain ⟨h, hh⟩ := Y₀.C.exists_valuationShift v
  let g : Y₀.C.fixer v := ⟨y.val, (U₀.full _).mp y.property⟩
  have hz : ∃ z, M.fixerReduction h (hh.fixer_le_integral M) g = L.point z := by
    apply L.exists_point_of_fixes_toral_grades hp hr Y₀.realizes hv
    intro d hd z hzt
    exact U₀.fixerReduction_fixes_toral M hh y hd z hzt (i.fixes_toralGrade y hy z hzt)
  obtain ⟨b, hb, he⟩ := M.exists_onTorus_of_fixerReduction Y₀.realizes h
    (hh.fixer_le_integral M) g hz
  let b' : U₀.compact.K := ⟨b.val, (U₀.full _).mpr b.property⟩
  exact ⟨b', hb, U₀.gradePerm_eq_of_fixerReduction M hh b' y he⟩

end Langlands.Endoscopy.Weighted.Facet

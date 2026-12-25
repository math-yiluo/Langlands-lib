import Langlands.Endoscopy.CoTempered.TransportMatching

/-! # Proof of `TransportMatchingStatement` -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification PacketTable PrincipalCuts MeasureTheory
universe u v w i g r o a b d

theorem transportMatching : TransportMatchingStatement.{u,v,w,i,g,r,o,a,b,d} := by
  intro W _ _ K B D y x p _ E H Y hg he rows rows' hr hr' hc hm f t t' htt m
  have ht : t' = cast (congrArg B.S.ConnectedTest hg) t :=
    (eq_of_heq ((cast_heq _ t).trans htt)).symm
  subst ht
  have ha : Measure.map Y.changeGL.symm (D.gl y).glGroup.haar = (D.gl x).glGroup.haar := by
    have h1 : Measurable (⇑Y.changeGL.symm) := Y.changeGL.symm.continuous.measurable
    have h2 : Measurable (⇑Y.changeGL) := Y.changeGL.continuous.measurable
    rw [← hm, Measure.map_map h1 h2]
    have hid : (⇑Y.changeGL.symm ∘ ⇑Y.changeGL) = id := funext Y.changeGL.symm_apply_apply
    rw [hid, Measure.map_id]
  apply (hr' _ _).mpr
  intro S hS
  obtain ⟨R,hR,⟨c⟩⟩ := hc S hS
  refine c.matches ha (connectedMap_haar (B := B) hg) ?_ (connectedMap_test (B := B) hg t)
    ((hr f t).mp m R hR)
  intro z
  exact (congrArg f.val (Y.changeGL.apply_symm_apply z)).symm

end Langlands.Endoscopy.CoTempered

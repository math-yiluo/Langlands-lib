import Langlands.Ngo.Hitchin.DiscBranch
import Langlands.Ngo.Hitchin.DiscBranchField

/-! # The integral branch through a point of a cover -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.Ngo.Hitchin
open NeutralKernel.Support.Disc

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

/-- The clopen integral branch through the prescribed closed point. -/
theorem discBranch : DiscBranchStatement.{u} := by
  intro k _ X Z H D v d _ _ _ p _ _ y hy hpy
  obtain ⟨W, i, _, _, _, _, _, _, z, hz, _⟩ := d.normal_part p y hpy
  obtain ⟨F, _, _, _, _, _, hlocal, q, hq, hq'⟩ :=
    branch_iso (k := k) (i ≫ pullback.fst d.p p.left)
  let A := integralClosure (PowerSeries k) F
  let m := q ≫ i ≫ pullback.snd d.p p.left
  have hm : m ≫ p.left = Spec.algebraMap (PowerSeries k) A ≫ d.p := by
    rw [← hq']
    simp only [m, Category.assoc, pullback.condition]
  have hl : pullback.lift (Spec.algebraMap (PowerSeries k) A) m hm.symm = q ≫ i := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, hq']
    · rw [pullback.lift_snd, Category.assoc]
  refine ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    hlocal, m, hm, ?_, ?_, ?_⟩
  · rw [hl]
    infer_instance
  · rw [hl]
    infer_instance
  · apply ((IsLocalRing.specializes_closedPoint (inv q z)).map m.continuous).mem_closed hy
    change (inv q ≫ q ≫ i ≫ pullback.snd d.p p.left) z = y
    rw [IsIso.inv_hom_id_assoc]
    exact hz

end Langlands.Ngo.Hitchin

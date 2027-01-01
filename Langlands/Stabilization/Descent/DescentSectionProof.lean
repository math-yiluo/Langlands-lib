import Langlands.Stabilization.Descent.DescentSection

/-! # Proof of the lifted section construction of MW VII.6.4 -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Stabilization.Descent

open Endoscopy.Data Endoscopy.Parameter TwistedElliptic

universe u v i

namespace DescentLift

variable {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  (D : DescentLift L)

private theorem section_mul (w v : W) :
    D.sectionMatrix (w * v) = D.sectionMatrix w * D.sectionMatrix v := by
  unfold sectionMatrix
  rw [D.crossed, D.abelian _ (D.t_mem w) _ (D.normalizes w _ (D.t_mem v)), map_mul]
  group

private theorem section_lifts (w : W) : (D.sectionMatrix w, w) ∈ L.group := by
  have ht : (D.t w, (1 : W)) ∈ L.group := D.le (D.t_mem w)
  simpa only [sectionMatrix, Prod.mul_def, Prod.fst_inv, Prod.snd_inv, inv_one, one_mul]
    using L.group.mul_mem (L.group.inv_mem ht) (D.lifts w)

private theorem intertwines (hb : ∀ w, D.defect w ∈ center L.toMatrixLGroup) (w : W) :
    D.s * L.twist * D.sectionMatrix w = D.defect w * D.sectionMatrix w * (D.s * L.twist) := by
  have hc := Subgroup.mem_centralizer_iff.mp (hb w).2 _ (D.le (D.t_mem w))
  have he := D.abelian _ D.s_mem _ (D.T.inv_mem (D.stable _ (D.t_mem w)))
  apply mul_left_cancel (a := D.t w)
  calc
    _ = D.t w * (D.s * (L.twist * D.t w * L.twist⁻¹)⁻¹) * (L.twist * D.r w) := by
      unfold sectionMatrix
      group
    _ = D.defect w * D.r w * (D.s * L.twist) := by
      rw [he, D.fixed]
      unfold defect
      group
    _ = _ := by
      rw [← mul_assoc (D.t w), ← mul_assoc (D.t w), hc]
      unfold sectionMatrix
      group

private theorem isCocycle (hb : ∀ w, D.defect w ∈ center L.toMatrixLGroup) :
    IsCocycle L.toMatrixLGroup D.defect := by
  refine ⟨?_, hb, ?_⟩
  · exact ((D.continuous.mul ((continuous_const.mul D.continuous).mul continuous_const).inv).mul
      continuous_const).mul ((D.r.continuous.mul continuous_const).mul D.r.continuous.inv).inv
  rintro ⟨x, w⟩ hx v
  change D.defect (w * v) = D.defect w * (x * D.defect v * x⁻¹)
  have hd : (D.sectionMatrix w)⁻¹ * x ∈ L.dual := by
    change ((D.sectionMatrix w)⁻¹ * x, (1 : W)) ∈ L.group
    simpa only [Prod.mul_def, Prod.fst_inv, Prod.snd_inv, inv_mul_cancel]
      using L.group.mul_mem (L.group.inv_mem (D.section_lifts w)) hx
  have hc := Subgroup.mem_centralizer_iff.mp (hb v).2 _ hd
  have ha : x * D.defect v * x⁻¹ = D.sectionMatrix w * D.defect v * (D.sectionMatrix w)⁻¹ := by
    calc
      _ = D.sectionMatrix w * ((D.sectionMatrix w)⁻¹ * x * D.defect v) * x⁻¹ := by group
      _ = _ := by rw [hc]; group
  rw [ha]
  apply mul_right_cancel (b := D.sectionMatrix (w * v) * (D.s * L.twist))
  calc
    _ = D.s * L.twist * D.sectionMatrix (w * v) := by rw [← mul_assoc, D.intertwines hb]
    _ = D.defect w * D.sectionMatrix w * (D.s * L.twist * D.sectionMatrix v) := by
      rw [D.section_mul, ← mul_assoc, D.intertwines hb, mul_assoc _ (D.s * L.twist)]
    _ = _ := by rw [D.intertwines hb, D.section_mul]; group

end DescentLift

theorem descentSection : DescentSectionStatement.{u,v,i} := by
  intro W _ _ L D hb
  refine ⟨D.isCocycle hb, D.intertwines hb, ?_⟩
  intro hL hs ι Wv _ _ f a ha hlocal
  let c : W →ₜ* ComplexGL L.n :=
    ⟨MonoidHom.mk' D.sectionMatrix D.section_mul, D.continuous.inv.mul D.r.continuous⟩
  let S : MatrixSection L D.defect := {
    s := D.s * L.twist
    s_mem := by rw [mul_inv_cancel_right]; exact D.le D.s_mem
    semisimple := hs
    c := c
    lifts := D.section_lifts
    cocycle := D.defect
    crossed := D.isCocycle hb
    class_eq := ⟨1, (center L.toMatrixLGroup).one_mem, fun x _ => by simp⟩
    intertwines := D.intertwines hb }
  refine ⟨⟨ha, D.defect, S.datum hL, rfl, hlocal⟩, rfl, rfl, c, fun _ => rfl, ?_⟩
  intro x w
  exact (S.mem_extension (x, w)).trans (S.kernel (x * (c w)⁻¹)).symm

end Langlands.Stabilization.Descent

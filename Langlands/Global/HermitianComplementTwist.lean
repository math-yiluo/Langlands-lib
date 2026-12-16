import Langlands.Global.HermitianFrameAxisOrbit
import Langlands.Global.HermitianUnitaryExtension

/-! # Transporting Hermitian isometries on an idempotent summand -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

open Langlands.Shimura Set

namespace Langlands.Global.WeilSiegel

variable {R D : Type} [CommRing R] [Ring D] [Algebra R D]
local notation "V" => (D × D × D)

/-- A change of the line coefficient on the complementary summand, preserving
the right lattice under both the unit and its inverse. -/
structure IsComplementFrameTwist (σ : AlgebraInvolution R D) (a d b : Dˣ) (e : R)
    (I : AddSubgroup D) : Prop where
  idem : e * e = e
  twist : (1-e) • (σ b.val * d.val * b.val) = (1-e) • a.val
  project : ∀ {x}, x ∈ I → (1-e) • x ∈ I
  right : ∀ {x}, x ∈ I → x * b.val ∈ I
  rightInv : ∀ {x}, x ∈ I → x * (↑b⁻¹ : D) ∈ I

/-- Left multiplication by the line factor on the first coordinate. -/
def frameLineChange (R : Type) [CommRing R] [Algebra R D] (b : Dˣ) : V ≃ₗ[R] V where
  toFun x := (b.val*x.1,x.2)
  invFun x := ((↑b⁻¹ : D)*x.1,x.2)
  left_inv x := by simp only [← mul_assoc,b.inv_mul,one_mul]
  right_inv x := by simp only [← mul_assoc,b.mul_inv,one_mul]
  map_add' x y := by simp [mul_add]
  map_smul' r x := by simp

namespace IsComplementFrameTwist

variable {σ : AlgebraInvolution R D} {a d b : Dˣ} {e : R} {I : AddSubgroup D}
    (h : IsComplementFrameTwist σ a d b e I)
local notation "p" => (1-e)
local notation "U" => (frameLineChange R b)
include h

theorem idem_compl : p * p = p := by rw [mul_sub,mul_one,sub_mul,one_mul,h.idem,sub_self,sub_zero]

theorem coeff : p • (σ (↑b⁻¹ : D) * a.val) = p • (d.val * b.val) := by
  rw [← mul_smul_comm, ← h.twist, mul_smul_comm, ← mul_assoc, ← mul_assoc,
    ← σ.apply_mul, b.mul_inv, σ.apply_one,one_mul]

theorem symm : IsComplementFrameTwist σ d a b⁻¹ e I where
  idem := h.idem
  twist := by rw [← smul_mul_assoc, h.coeff,smul_mul_assoc,mul_assoc,b.mul_inv,mul_one]
  project := h.project
  right := h.rightInv
  rightInv := by simpa only [inv_inv] using @h.right

theorem pair (x y : V) :
    p • framePair σ d.val (U x) (U y) = p • framePair σ a.val x y := by
  change p • (σ (b.val * x.1) * d.val * (b.val * y.1) + _) = _
  have ht := congrArg (fun z => σ x.1 * z * y.1) h.twist
  simp only [mul_smul_comm,smul_mul_assoc,mul_assoc] at ht
  simp only [framePair,σ.apply_mul,smul_add,mul_assoc,ht]
  rfl

private theorem projections (F : V ≃ₗ[R] V) (x : V) :
    e • (e • x + p • F x) = e • x ∧ p • (e • x + p • F x) = p • F x := by
  have hz : p * e = 0 := by rw [sub_mul,one_mul,h.idem,sub_self]
  have hz' : e * p = 0 := (mul_comm _ _).trans hz
  simp only [smul_add,smul_smul,h.idem,h.idem_compl,hz,hz',zero_smul,zero_add,add_zero,and_self]

private theorem glue_inverse (F : V ≃ₗ[R] V) (x : V) :
    e • (e • x + p • F x) + p • F.symm (e • x + p • F x) = x := by
  rw [(h.projections F x).1, ← map_smul,(h.projections F x).2,map_smul,
    LinearEquiv.symm_apply_apply,← add_smul,add_sub_cancel,one_smul]

/-- Act trivially on `e` and by the given linear automorphism on `1-e`. -/
def glue (F : V ≃ₗ[R] V) : V ≃ₗ[R] V where
  toFun x := e • x + p • F x
  invFun x := e • x + p • F.symm x
  left_inv := h.glue_inverse F
  right_inv := h.glue_inverse F.symm
  map_add' x y := by rw [map_add,smul_add,smul_add,add_add_add_comm]
  map_smul' r x := by rw [map_smul,smul_add,smul_comm e r,smul_comm p r]; rfl

/-- Conjugate by the line change on the complementary summand and extend by
the identity on the selected summand. -/
def transport (g : frameUnitary σ a.val) : frameUnitary σ d.val := by
  let F := (U).symm.trans (g.val.trans U)
  have hp (x y : V) : p • framePair σ d.val (F x) (F y) = p • framePair σ d.val x y := by
    change p • framePair σ d.val (U (g.val ((U).symm x))) (U (g.val ((U).symm y))) = _
    rw [h.pair,g.property,← h.pair,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  refine ⟨h.glue F,?_⟩
  intro x y
  have hx := h.projections F x
  have hy := h.projections F y
  have hs (u v : V) : framePair σ d.val u v =
      framePair σ d.val (e • u) (e • v) + framePair σ d.val (p • u) (p • v) := by
    rw [framePair_smul_idempotent σ _ h.idem,framePair_smul_idempotent σ _ h.idem_compl,
      ← add_smul,add_sub_cancel,one_smul]
  change framePair σ d.val (e • x + p • F x) (e • y + p • F y) = _
  rw [hs,hx.1,hy.1,hx.2,hy.2,framePair_smul_idempotent σ _ h.idem_compl,hp,
    ← framePair_smul_idempotent σ _ h.idem_compl,← hs]

theorem transport_apply (g : frameUnitary σ a.val) (x : V) :
    (h.transport g).val x = e • x + p • U (g.val ((U).symm x)) := rfl

theorem transport_compl (g : frameUnitary σ a.val) (x : V) :
    p • (h.transport g).val x = p • U (g.val ((U).symm x)) :=
  (h.projections ((U).symm.trans (g.val.trans U)) x).2

variable (H : IsFrameCongruenceLevel σ a.val I) (K : IsFrameCongruenceLevel σ d.val I)
include H

theorem adjoint_rightInv {z : D} (hz : z ∈ I) : σ (↑b⁻¹ : D) * z ∈ I := by
  simpa only [σ.apply_mul,σ.apply_apply] using H.stable (h.rightInv (H.stable hz))

theorem weighted_project {x : V} (hx : x ∈ frameCongruenceLattice a.val I) :
    p • U x ∈ frameCongruenceLattice d.val I := by
  refine ⟨?_,h.project hx.2.1,h.project hx.2.2⟩
  change d.val * (p • (b.val*x.1)) ∈ I
  rw [mul_smul_comm,← mul_assoc,← smul_mul_assoc,← h.coeff,smul_mul_assoc,mul_assoc]
  exact h.project (h.adjoint_rightInv H hx.1)

/-- Congruence is preserved by the transported isometry on the complementary
summand. Its displacement on the selected summand is zero. -/
theorem transport_mem {g : frameUnitary σ a.val} (hg : g ∈ frameCongruenceSubgroup H) :
    h.transport g ∈ frameCongruenceSubgroup K := by
  have step (x : V) (hx : g.val ((U).symm x) - (U).symm x ∈ frameCongruenceLattice a.val I) :
      (h.transport g).val x - x ∈ frameCongruenceLattice d.val I := by
    have hp := h.weighted_project H hx
    rw [map_sub,LinearEquiv.apply_symm_apply,smul_sub,sub_smul,sub_smul,one_smul,one_smul] at hp
    rw [h.transport_apply,sub_smul,one_smul]
    convert hp using 1
    abel
  have h₁ : (U).symm (1,0,0) = frameRight (↑b⁻¹ : D) (1,0,0) := by
    ext <;> simp [frameLineChange,frameRight]
  refine ⟨step _ ?_,step _ ?_,step _ ?_⟩
  · rw [h₁,frameUnitary_right σ a.val a.isUnit]
    have hz : g.val (1,0,0) - (1,0,0) ∈ frameCongruenceLattice a.val I := hg.1
    have he (x y : V) (t : D) : frameRight t x - frameRight t y = frameRight t (x-y) := by
      ext <;> simp [frameRight,sub_mul]
    rw [he]
    refine ⟨?_,h.rightInv hz.2.1,h.rightInv hz.2.2⟩
    rw [frameRight,← mul_assoc]
    exact h.rightInv hz.1
  · rw [show (U).symm (0,1,0) = (0,1,0) by simp [frameLineChange]]
    exact hg.2.1
  · rw [show (U).symm (0,0,1) = (0,0,1) by simp [frameLineChange]]
    exact hg.2.2

end IsComplementFrameTwist
end Langlands.Global.WeilSiegel

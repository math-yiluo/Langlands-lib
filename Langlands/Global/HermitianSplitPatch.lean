import Langlands.Global.HermitianLineUnitary

/-! # Joining a scalar and a conjugated similitude along an idempotent -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
open Langlands.Shimura Langlands.Shimura.AlgebraInvolution

namespace Langlands.Global.WeilSiegel

variable {R D : Type} [CommRing R] [Ring D] [Algebra R D]
    {σ τ ρ : AlgebraInvolution R D} {e f : R} {c d : D ≃ₐ[R] D}

/-- An algebra isomorphism intertwining involutions after scalar projection. -/
def IsFrameConjugacyOn (σ τ : AlgebraInvolution R D) (f : R) (c : D ≃ₐ[R] D) : Prop :=
  ∀ x : D, f • c (σ x) = f • τ (c x)

theorem IsFrameConjugacyOn.symm (hc : IsFrameConjugacyOn σ τ f c) :
    IsFrameConjugacyOn τ σ f c.symm := by
  intro x
  apply c.injective
  rw [map_smul,map_smul,c.apply_symm_apply,hc,c.apply_symm_apply]

theorem IsFrameConjugacyOn.trans (hc : IsFrameConjugacyOn σ τ f c)
    (hd : IsFrameConjugacyOn τ ρ f d) : IsFrameConjugacyOn σ ρ f (c.trans d) := by
  intro x
  rw [AlgEquiv.trans_apply,AlgEquiv.trans_apply,← map_smul,hc,map_smul,hd]

/-- A factor of the form coefficient gives the conjugacy on the chosen summand. -/
theorem IsFrameAdjoint.conjugacyOn {a : D} (ht : IsFrameAdjoint σ a τ)
    (w : Dˣ) (hw : f • (σ w.val * w.val) = f • a) :
    IsFrameConjugacyOn τ σ f (MulSemiringAction.toAlgEquiv R D (ConjAct.toConjAct w)) := by
  intro x
  change f • (w.val * τ x * (↑w⁻¹ : D)) = f • σ (w.val * x * (↑w⁻¹ : D))
  apply (σ.units w).isUnit.mul_left_cancel
  apply w.isUnit.mul_right_cancel
  change σ w.val * _ * _ = σ w.val * _ * _
  have hi : σ w.val * σ (↑w⁻¹ : D) = 1 := by
    rw [← σ.apply_mul,w.inv_mul,σ.apply_one]
  rw [mul_smul_comm,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,
    σ.apply_mul,σ.apply_mul,← mul_assoc (σ w.val) (σ (↑w⁻¹ : D)),hi,one_mul,
    mul_assoc (σ w.val) (w.val * τ x * _),mul_assoc (w.val * τ x),w.inv_mul,mul_one,
    ← mul_assoc (σ w.val),mul_assoc (σ x),← smul_mul_assoc,hw,← mul_smul_comm,hw,
    smul_mul_assoc,mul_smul_comm,ht.adjoint]

/-- Combine two elements by the projections `e` and `1-e`. -/
def framePatch (e : R) (x y : D) : D := e • x + (1-e) • y

theorem framePatch_mul (he : e*e = e) (x y z t : D) :
    framePatch e x y * framePatch e z t = framePatch e (x*z) (y*t) := by
  have h₁ : e*(1-e) = 0 := by rw [mul_sub,mul_one,he,sub_self]
  have h₂ : (1-e)*e = 0 := by rw [mul_comm,h₁]
  have h₃ : (1-e)*(1-e) = 1-e := by rw [sub_mul,one_mul,h₁,sub_zero]
  simp only [framePatch,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_add,smul_smul,
    he,h₁,h₂,h₃,zero_smul,add_zero,zero_add]

theorem framePatch_same (e : R) (x : D) : framePatch e x x = x := by
  rw [framePatch,← add_smul,add_sub_cancel,one_smul]

theorem framePatch_sub_one (e : R) (x y : D) :
    framePatch e x y - 1 = e • (x-1) + (1-e) • (y-1) := by
  calc
    _ = framePatch e x y - framePatch e (1 : D) 1 := by rw [framePatch_same]
    _ = _ := by rw [framePatch,framePatch,smul_sub,smul_sub]; abel

/-- The unit equal to a scalar on one part and to an algebraic image on the other. -/
def framePatchUnit (he : e*e = e) (c : D ≃ₐ[R] D) (u : Rˣ) (x : Dˣ) : Dˣ where
  val := framePatch e (algebraMap R D u.val) (c x.val)
  inv := framePatch e (algebraMap R D (↑u⁻¹ : R)) (c (↑x⁻¹ : D))
  val_inv := by
    rw [framePatch_mul he,← _root_.map_mul,← _root_.map_mul,u.mul_inv,x.mul_inv,
      _root_.map_one,_root_.map_one,framePatch_same]
  inv_val := by
    rw [framePatch_mul he,← _root_.map_mul,← _root_.map_mul,u.inv_mul,x.inv_mul,
      _root_.map_one,_root_.map_one,framePatch_same]

/-- A scalar square root of the first part of the multiplier and a conjugacy
on the second part suffice to transfer a similitude without changing the multiplier. -/
theorem IsFrameConjugacyOn.patch_similitude (hc : IsFrameConjugacyOn σ τ (1-e) c)
    (he : e*e = e) {u r : Rˣ} (hu : u.val * u.val = 1 + e*(r.val - 1))
    {x : Dˣ} (hx : (x,r) ∈ σ.similitudes) :
    (framePatchUnit he c u x,r) ∈ τ.similitudes := by
  rw [τ.mem_similitudes_iff]
  let s := algebraMap R D
  have hp : e * (u.val * u.val) = e * r.val := by
    rw [hu,mul_add,mul_one,← mul_assoc,he,mul_sub,mul_one,add_sub_cancel]
  have hτ : τ (framePatch e (s u.val) (c x.val)) =
      framePatch e (s u.val) (c (σ x.val)) := by
    rw [framePatch,τ.apply_add,τ.apply_smul,τ.apply_smul,← hc,framePatch]
    rw [show τ (s u.val) = s u.val from τ.apply_algebraMap _]
  have hs : e • (s u.val * s u.val) = e • s r.val := by
    rw [← _root_.map_mul,Algebra.smul_def,Algebra.smul_def]
    exact (s.map_mul _ _).symm.trans ((congrArg s hp).trans (s.map_mul _ _))
  change framePatch e (s u.val) (c x.val) * τ (framePatch e (s u.val) (c x.val)) = s r.val
  have hx' : x.val * σ x.val = algebraMap R D r.val := (σ.mem_similitudes_iff _).mp hx
  rw [hτ,framePatch_mul he,← _root_.map_mul c,hx',c.commutes,framePatch,hs]
  exact framePatch_same e (s r.val)

end Langlands.Global.WeilSiegel

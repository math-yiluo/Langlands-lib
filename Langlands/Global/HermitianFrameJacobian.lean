import Langlands.Global.HermitianPlaneAction

/-! # Two augmented tangent maps for the Hermitian frame orbits -/
noncomputable section
set_option autoImplicit false
open Langlands.Shimura Module

namespace Langlands.Global.WeilSiegel

private theorem abs_det_of_involution {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (f : E →ₗ[ℝ] E) (h : Function.Involutive f) :
    |LinearMap.det f| = 1 := by
  have hh : f.comp f = LinearMap.id := LinearMap.ext h
  have hs : |LinearMap.det f| * |LinearMap.det f| = 1 := by
    rw [← abs_mul, ← LinearMap.det_comp, hh, LinearMap.det_id, abs_one]
  nlinarith [abs_nonneg (LinearMap.det f)]

section Triple
variable {A : Type*} [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
local notation "X" => (A × A × A)
local notation "M" => (A →ₗ[ℝ] A)

private def frameFlip : X →ₗ[ℝ] X where
  toFun x := (x.2.2,x.2.1,x.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def frameReflection (f g : M) : X →ₗ[ℝ] X where
  toFun x := (x.1, f x.1 - x.2.1, g x.1 - x.2.2)
  map_add' x y := by simp [add_sub_add_comm]
  map_smul' r x := by simp [smul_sub]

private def frameShear (f g : M) : X →ₗ[ℝ] X :=
  (frameReflection f g).comp (frameReflection 0 0)

omit [FiniteDimensional ℝ A] in
private theorem frameShear_apply (f g : M) (x y z : A) :
    frameShear f g (x,y,z) = (x, y + f x, z + g x) := by
  simp [frameShear,frameReflection,add_comm]

private theorem abs_det_frameFlip : |LinearMap.det (frameFlip (A := A))| = 1 :=
  abs_det_of_involution _ (fun _ => rfl)

private theorem abs_det_frameShear (f g : M) : |LinearMap.det (frameShear f g)| = 1 := by
  have h (u v : M) : |LinearMap.det (frameReflection u v)| = 1 :=
    abs_det_of_involution _ (fun x => by simp [frameReflection])
  rw [frameShear,LinearMap.det_comp,abs_mul,h,h,one_mul]

/-- The triple shear $(x,y,z)\mapsto(x+Pz,y+x+Qz,z)$. -/
private def frameTripleShear (P Q : M) : X →ₗ[ℝ] X :=
  frameFlip.comp ((frameShear Q P).comp (frameFlip.comp (frameShear LinearMap.id 0)))

omit [FiniteDimensional ℝ A] in
private theorem frameTripleShear_apply (P Q : M) (x y z : A) :
    frameTripleShear P Q (x,y,z) = (x + P z, y + x + Q z, z) := by
  simp only [frameTripleShear,LinearMap.comp_apply,frameShear_apply,LinearMap.id_apply,
    LinearMap.zero_apply,add_zero]
  change frameFlip (frameShear Q P (z,y+x,x)) = _
  rw [frameShear_apply]
  rfl

private theorem abs_det_frameTripleShear (P Q : M) :
    |LinearMap.det (frameTripleShear P Q)| = 1 := by
  simp only [frameTripleShear,LinearMap.det_comp,abs_mul,abs_det_frameFlip,
    abs_det_frameShear,one_mul]

/-- For a null vector, take the skew part of the full level variable before
shearing and keep the full level variable as the last component. -/
def frameNullJacobian (P Q S : M) : X →ₗ[ℝ] X :=
  (frameTripleShear (P.comp S) (Q.comp S)).comp frameFlip

omit [FiniteDimensional ℝ A] in
theorem frameNullJacobian_apply (P Q S : M) (w b c : A) :
    frameNullJacobian P Q S (w,b,c) = (c + P (S w), b + c + Q (S w), w) :=
  frameTripleShear_apply (P.comp S) (Q.comp S) c b w

theorem abs_det_frameNullJacobian (P Q S : M) : |LinearMap.det (frameNullJacobian P Q S)| = 1 := by
  rw [frameNullJacobian,LinearMap.det_comp,abs_mul,abs_det_frameTripleShear,abs_det_frameFlip,one_mul]

end Triple

section Algebra
variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    (τ : AlgebraInvolution ℝ A) (a : Aˣ)
local notation "X" => (A × A × A)
local notation "M" => (A →ₗ[ℝ] A)
local notation "U" => LinearMap.mulLeft ℝ ((a⁻¹ : Aˣ) : A)
local notation "R" => LinearMap.mulRight ℝ (a : A)
local notation "T" => LinearMap.comp R (-AlgebraInvolution.linear τ)

private def frameDiagonal : X →ₗ[ℝ] X := (U).prodMap ((T).prodMap T)

omit [FiniteDimensional ℝ A] in
private theorem frameMultiplier_left_inv : (U).comp (LinearMap.mulLeft ℝ (a : A)) = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change (↑a⁻¹ : A) * ((a : A) * x) = x
    rw [← mul_assoc,Units.inv_mul,one_mul]

omit [FiniteDimensional ℝ A] in
theorem det_frameMultiplier_ne_zero : LinearMap.det (LinearMap.mulLeft ℝ (a : A)) ≠ 0 := by
  have h := congrArg LinearMap.det (frameMultiplier_left_inv a)
  rw [LinearMap.det_comp,LinearMap.det_id] at h
  exact right_ne_zero_of_mul_eq_one h

private theorem abs_det_frameDiagonal
    (h : LinearMap.det R = LinearMap.det (LinearMap.mulLeft ℝ (a : A))) :
    |LinearMap.det (frameDiagonal τ a)| = |LinearMap.det (LinearMap.mulLeft ℝ (a : A))| := by
  have he := frameMultiplier_left_inv a
  have ht : |LinearMap.det (-τ.linear)| = 1 := by
    apply abs_det_of_involution
    intro x
    simp only [LinearMap.neg_apply,map_neg,neg_neg]
    exact τ.apply_apply x
  rw [frameDiagonal,LinearMap.det_prodMap,LinearMap.det_prodMap,LinearMap.det_comp,h,
    abs_mul,abs_mul,abs_mul,ht,mul_one,← mul_assoc,← abs_mul,← LinearMap.det_comp,he,
    LinearMap.det_id,abs_one,one_mul]

/-- For a vector of value `a`, the normal direction is restored in the
last component after applying the shift to the tangent coordinates. -/
def frameUnitJacobian (Q S : M) : X →ₗ[ℝ] X :=
  let H := (LinearMap.id - S).comp (LinearMap.mulLeft ℝ (a : A))
  (frameTripleShear (-U) Q).comp ((frameShear (-(U).comp H - Q.comp H) H).comp
    (frameDiagonal τ a))

omit [FiniteDimensional ℝ A] in
theorem frameUnitJacobian_apply (Q S : M) (w b c : A) :
    frameUnitJacobian τ a Q S (w,b,c) =
      ((↑a⁻¹ : A) * S w - (↑a⁻¹ : A) * (-τ c * a),
       -τ b * a + (↑a⁻¹ : A) * S w + Q (-τ c * a), -τ c * a + (w - S w)) := by
  let H := (LinearMap.id - S).comp (LinearMap.mulLeft ℝ (a : A))
  have hh : H ((↑a⁻¹ : A) * w) = w - S w := by
    change (LinearMap.id - S : M) ((a : A) * ((↑a⁻¹ : A) * w)) = _
    rw [← mul_assoc,Units.mul_inv,one_mul]
    rfl
  change frameTripleShear (-U) Q (frameShear (-(U).comp H - Q.comp H) H
    ((↑a⁻¹ : A) * w,-τ b * a,-τ c * a)) = _
  rw [frameShear_apply,frameTripleShear_apply]
  simp only [LinearMap.sub_apply,LinearMap.neg_apply,LinearMap.comp_apply,hh,
    LinearMap.mulLeft_apply,mul_sub,map_add]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> abel

theorem abs_det_frameUnitJacobian (Q S : M)
    (h : LinearMap.det R = LinearMap.det (LinearMap.mulLeft ℝ (a : A))) :
    |LinearMap.det (frameUnitJacobian τ a Q S)| = |LinearMap.det (LinearMap.mulLeft ℝ (a : A))| := by
  simp only [frameUnitJacobian,LinearMap.det_comp,abs_mul,abs_det_frameTripleShear,
    abs_det_frameShear,one_mul,abs_det_frameDiagonal τ a h]

end Algebra
end Langlands.Global.WeilSiegel

import Langlands.Global.HermitianFrameVariation
import Langlands.Global.HermitianNullCoordinates
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # First variations in hyperbolic frame coordinates -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
open Langlands.Shimura Module Filter
open scoped _root_.Topology

namespace Langlands.Global.WeilSiegel
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
    (τ : AlgebraInvolution ℝ A) (a : A) (ha : τ a = a)
local notation "X" => (A × A × A)
local notation "U" => frameUnitary τ a

/-- The unit coordinate near one, extended by one off the unit locus. -/
def frameNearbyUnit (b : A) : Aˣ := by
  classical
  exact if h : IsUnit (1+b) then h.unit else 1

omit [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] in
theorem frameNearbyUnit_val {b : A} (h : IsUnit (1+b)) : (frameNearbyUnit b).val = 1+b := by
  simp [frameNearbyUnit,h]

omit [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] in
@[simp] theorem frameNearbyUnit_zero : frameNearbyUnit (0 : A) = 1 := by
  apply Units.ext
  rw [frameNearbyUnit_val (by simp),add_zero,Units.val_one]

/-- The pivot normalized at the identity, with free skew coordinate `s`. -/
def frameBallPivot (p b s : A) (hs : τ s = -s) : U := by
  let q := s - (2 : ℝ)⁻¹ • (τ p * a * p)
  have hq : τ p * a * p + (q + τ q) = 0 := by
    have hsub (r z : A) : τ (r-z) = τ r - τ z := map_sub τ.linear r z
    unfold q
    rw [hsub,hs,τ.apply_smul,τ.apply_mul,τ.apply_mul,ha,τ.apply_apply,← mul_assoc,
      sub_add_sub_comm,add_neg_cancel,← add_smul,show (2:ℝ)⁻¹ + 2⁻¹ = 1 by norm_num,
      one_smul,zero_sub,add_neg_cancel]
  exact ⟨framePivot τ a p (frameNearbyUnit b) q,framePivot_pair τ a p _ q ha hq⟩

omit [FiniteDimensional ℝ A] in
theorem frameBallPivot_apply (p b s : A) (hs : τ s = -s) (x y z : A) :
    (frameBallPivot τ a ha p b s hs).val (x,y,z) = (x+p*y,(frameNearbyUnit b).val*y,
      (↑(τ.units (frameNearbyUnit b))⁻¹ : A) *
      (z+(s-(2:ℝ)⁻¹ • (τ p*a*p))*y-τ p*a*x)) := rfl

omit [FiniteDimensional ℝ A] in
@[simp] theorem frameBallPivot_zero (h : τ 0 = -0) : frameBallPivot τ a ha 0 0 0 h = 1 := by
  apply Subtype.ext
  apply LinearEquiv.ext
  rintro ⟨x,y,z⟩
  change (frameBallPivot τ a ha 0 0 0 h).val (x,y,z) = (x,y,z)
  simp [frameBallPivot_apply]

/-- The conjugate pivot fixes the middle vector and gives the unipotent radical. -/
def frameBallRadical (p s : A) (hs : τ s = -s) : U :=
  frameInterchange τ a * frameBallPivot τ a ha p 0 s hs * frameInterchange τ a

omit [FiniteDimensional ℝ A] in
theorem frameBallRadical_apply (p s : A) (hs : τ s = -s) (x y z : A) :
    (frameBallRadical τ a ha p s hs).val (x,y,z) =
      (x+p*z, y+(s-(2:ℝ)⁻¹ • (τ p*a*p))*z-τ p*a*x,z) := by
  change (frameInterchange τ a).val ((frameBallPivot τ a ha p 0 s hs).val (x,z,y)) = _
  simp [frameBallPivot_apply,frameInterchange]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem nearbyUnit_derivative (b : E →L[ℝ] A) :
    HasStrictFDerivAt (fun z => (frameNearbyUnit (b z)).val) b 0 := by
  let : CompleteSpace A := FiniteDimensional.complete ℝ A
  have h := b.hasStrictFDerivAt (x := 0) |>.const_add 1
  apply h.congr_of_eventuallyEq
  have hu : ∀ᶠ z in 𝓝 (0 : E), IsUnit (1 + b z) := by
    apply h.hasFDerivAt.continuousAt.eventually
    exact Units.isOpenEmbedding_val.isOpen_range.mem_nhds (show IsUnit (1 + b 0) by simp)
  exact hu.mono fun z hz => (frameNearbyUnit_val hz).symm

private theorem nearbyUnit_inverse_derivative (b : E →L[ℝ] A) :
    HasStrictFDerivAt (fun z => (↑(τ.units (frameNearbyUnit (b z)))⁻¹ : A))
      (-(τ.linear.toContinuousLinearMap.comp b)) 0 := by
  let : CompleteSpace A := FiniteDimensional.complete ℝ A
  have h := τ.linear.toContinuousLinearMap.hasStrictFDerivAt.comp (0 : E)
    (nearbyUnit_derivative b)
  have h₁ : τ.linear.toContinuousLinearMap (frameNearbyUnit (b 0)).val = 1 := by simp
  have hi := hasStrictFDerivAt_ringInverse (𝕜 := ℝ) (1 : Aˣ)
  rw [Units.val_one,← h₁] at hi
  have hh := hi.comp (0 : E) h
  have he (z) : Ring.inverse (τ.linear.toContinuousLinearMap (frameNearbyUnit (b z)).val) =
      (↑(τ.units (frameNearbyUnit (b z)))⁻¹ : A) := Ring.inverse_unit (τ.units (frameNearbyUnit (b z)))
  simp only [he] at hh
  apply hh.congr_fderiv
  apply ContinuousLinearMap.ext
  intro z
  simp

set_option maxHeartbeats 700000 in
theorem hasFrameVariation_pivot (p b s : E →L[ℝ] A) (hs : ∀ w, τ (s w) = -s w) :
    HasFrameVariation (fun w => frameBallPivot τ a ha (p w) (b w) (s w) (hs w))
      (fun w v => (p w * v.2.1,b w * v.2.1,
        (s w * v.2.1 - τ (p w)*a*v.1) - τ (b w)*v.2.2)) := by
  refine ⟨?_,?_⟩
  · simp
  rintro ⟨x,y,z⟩
  have hp := p.hasStrictFDerivAt (x := 0)
  have ht := τ.linear.toContinuousLinearMap.hasStrictFDerivAt.comp (0 : E) hp
  have hl := ht.mul_const' a
  have hq := (s.hasStrictFDerivAt (x := 0)).sub ((hl.mul' hp).const_smul ((2:ℝ)⁻¹))
  have hz := ((hq.mul_const' y).const_add z).sub (hl.mul_const' x)
  have h := ((hp.mul_const' y).const_add x).prodMk (((nearbyUnit_derivative b).mul_const' y).prodMk
    ((nearbyUnit_inverse_derivative τ b).mul' hz))
  refine ⟨_,h,?_⟩
  intro w
  simp [sub_eq_add_neg,add_comm,add_left_comm]

set_option maxHeartbeats 600000 in
theorem hasFrameVariation_radical (p s : E →L[ℝ] A) (hs : ∀ w, τ (s w) = -s w) :
    HasFrameVariation (fun w => frameBallRadical τ a ha (p w) (s w) (hs w))
      (fun w v => (p w * v.2.2,s w * v.2.2 - τ (p w)*a*v.1,0)) := by
  refine ⟨?_,?_⟩
  · apply Subtype.ext
    apply LinearEquiv.ext
    rintro ⟨x,y,z⟩
    simp [frameBallRadical_apply]
  rintro ⟨x,y,z⟩
  obtain ⟨d,hd,he⟩ := (hasFrameVariation_pivot τ a ha p 0 s hs).translate
    (frameInterchange τ a) (x,z,y)
  refine ⟨d,hd,?_⟩
  intro w
  rw [he]
  simp [frameInterchange]

omit [FiniteDimensional ℝ A] in
/-- Extend a differentiable family of line isometries by the identity. -/
theorem hasFrameVariation_line (u : E → frameLineGroup τ a) (hu : u 0 = 1)
    (d : E →L[ℝ] A) (hd : HasStrictFDerivAt (fun z => (u z).val.val) d 0) :
    HasFrameVariation (fun z => frameLineIsometry τ a (u z).val (u z).property)
      (fun z v => (d z * v.1,0,0)) := by
  refine ⟨?_,?_⟩
  · rw [hu]
    apply Subtype.ext
    apply LinearEquiv.ext
    rintro ⟨x,y,z⟩
    change ((1 : A)*x,y,z) = (x,y,z)
    rw [one_mul]
  rintro ⟨x,y,z⟩
  have h := (hd.mul_const' x).prodMk (hasStrictFDerivAt_const (y,z) (0 : E))
  exact ⟨_,h,fun _ => rfl⟩

end Langlands.Global.WeilSiegel

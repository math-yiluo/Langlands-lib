import Langlands.Global.HermitianUnitaryExtension
import Langlands.Global.HermitianRationalOrbits
import Langlands.Global.HermitianFrameMeasure

/-! # Transport to the middle-unit chart of a Hermitian fiber -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 850000

open MeasureTheory Langlands.Shimura Module Set
open scoped TensorProduct

namespace Langlands.Global.WeilSiegel

section Pivot
variable {R D : Type} [CommRing R] [Ring D] [Algebra R D] (σ : AlgebraInvolution R D) (a : D)
    (x : D) (y : Dˣ) (q : D)
local notation "V" => (D × D × D)

/-- A triangular transformation followed by a change of hyperbolic coordinates. -/
def framePivot : V ≃ₗ[R] V where
  toFun p := (p.1 + x * p.2.1, y.val * p.2.1,
    (↑(σ.units y)⁻¹ : D) * (p.2.2 + q * p.2.1 - σ x * a * p.1))
  invFun p :=
    let r := (↑y⁻¹ : D) * p.2.1
    let t := p.1 - x * r
    (t, r, (σ.units y).val * p.2.2 + σ x * a * t - q * r)
  left_inv p := by
    simp only [← mul_assoc (↑y⁻¹ : D) y.val, ← mul_assoc (σ.units y).val (↑(σ.units y)⁻¹ : D),
      Units.inv_mul, Units.mul_inv, one_mul, add_sub_cancel_right, sub_add_cancel]
  right_inv p := by
    simp only [← mul_assoc y.val (↑y⁻¹ : D), ← mul_assoc (↑(σ.units y)⁻¹ : D) (σ.units y).val,
      Units.inv_mul, Units.mul_inv, one_mul, add_sub_cancel_right, sub_add_cancel]
  map_add' p u := by
    ext <;> simp [mul_add, mul_sub] <;> abel
  map_smul' c p := by
    ext <;> simp [← smul_add, ← smul_sub]

private theorem framePivot_last (t : D) :
    σ y * ((↑(σ.units y)⁻¹ : D) * t) = t ∧ σ ((↑(σ.units y)⁻¹ : D) * t) * y = σ t := by
  have h : σ y * ((↑(σ.units y)⁻¹ : D) * t) = t := by
    rw [← σ.units_val, ← mul_assoc, Units.mul_inv, one_mul]
  exact ⟨h, by simpa only [σ.apply_mul, σ.apply_apply] using congrArg σ h⟩

theorem framePivot_pair (ha : σ a = a) (hq : σ x * a * x + (q + σ q) = 0) (p u : V) :
    framePair σ a (framePivot σ a x y q p) (framePivot σ a x y q u) = framePair σ a p u := by
  have hsub (r s : D) : σ (r - s) = σ r - σ s := map_sub σ.linear r s
  simp only [framePair, framePivot, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [σ.apply_mul (y.val), mul_assoc (σ p.2.1), (framePivot_last σ y _).1,
    ← mul_assoc _ y.val, (framePivot_last σ y _).2]
  simp only [hsub, σ.apply_add, σ.apply_mul, σ.apply_apply, ha]
  conv_rhs => rw [← add_zero (_ + _), ← mul_zero (σ p.2.1), ← zero_mul u.2.1, ← hq]
  noncomm_ring

/-- The transformation taking the hyperbolic vector `(0,1,c)` to `(x,y,z)`
with the same value and invertible middle coordinate. -/
def frameChartIsometry (ha : σ a = a) (c z : D)
    (h : framePair σ a (x,y.val,z) (x,y.val,z) = c + σ c) : frameUnitary σ a :=
  ⟨framePivot σ a x y (σ y * z - c), framePivot_pair σ a x y _ ha (by
    have hs (r s : D) : σ (r - s) = σ r - σ s := map_sub σ.linear r s
    simp only [hs, σ.apply_mul, σ.apply_apply]
    unfold framePair at h
    rw [show σ x * a * x = c + σ c - (σ y * z + σ z * y) from eq_sub_of_add_eq h]
    abel)⟩

theorem frameChartIsometry_apply (ha : σ a = a) (c z : D)
    (h : framePair σ a (x,y.val,z) (x,y.val,z) = c + σ c) :
    (frameChartIsometry σ a x y ha c z h).val (0,1,c) = (x,y.val,z) := by
  change (0 + x * 1, y.val * 1,
    (↑(σ.units y)⁻¹ : D) * (c + (σ y * z - c) * 1 - σ x * a * 0)) = _
  rw [mul_one,mul_one,mul_one,mul_zero,sub_zero,add_sub_cancel,zero_add,
    ← σ.units_val,← mul_assoc,Units.inv_mul,one_mul]

end Pivot

variable {B : Type} [Ring B] [Algebra ℚ B] [Nontrivial B] [Module.Finite ℚ B]
    (σ : AlgebraInvolution ℚ B) (a : rationalLevels σ)
    (ha : IsUnit (a : B)) (hdiv : ∀ t : B, t ≠ 0 → IsUnit t)
    (i : rationalLevels σ)

section Extension
variable (R : Type) [CommRing R] [Algebra ℚ R]
local notation "D" => (R ⊗[ℚ] B)
local notation "τ" => σ.baseChange R
local notation "A" => (1 ⊗ₜ[ℚ] (a : B) : D)
local notation "v" => Subtype.val (frameRepresentative σ a i)

include ha hdiv in
/-- Over any rational coefficient algebra, the orbit of the rational representative
contains the middle-unit chart of the extended fiber. -/
theorem exists_extendedFrameUnitary_of_middle (p : D × D × D)
    (h : framePair τ A p p = 1 ⊗ₜ[ℚ] (i : B)) (hu : IsUnit p.2.1) :
    ∃ g : extendedFrameUnitary σ a R, g.val.symm (frameExtension R v) = p := by
  let c : B := (2 : ℚ)⁻¹ • (i : B)
  have hi : σ i = i := sub_eq_zero.mp i.property
  have hc : c + σ c = i := by
    unfold c
    rw [σ.apply_smul, hi, ← smul_add, ← two_smul ℚ, inv_smul_smul₀ two_ne_zero]
  have hσ : σ a = a := sub_eq_zero.mp a.property
  have hp : framePair σ a (0,1,c) (0,1,c) = i := by simpa [framePair] using hc
  obtain ⟨g,hg⟩ := exists_frameUnitary σ (a : B) hdiv hσ ha v (0,1,c)
    (frameRepresentative σ a i).property.1 (by simp)
    ((frameRepresentative σ a i).property.2.trans hp.symm)
  have hτ : τ A = A := by simp [hσ]
  let C : D := 1 ⊗ₜ[ℚ] c
  have he : framePair τ A (p.1,hu.unit.val,p.2.2) (p.1,hu.unit.val,p.2.2) = C + τ C := by
    change framePair τ A p p = _
    rw [h, ← hc]
    simp [C, TensorProduct.tmul_add]
  let k := frameChartIsometry τ A p.1 hu.unit hτ C p.2.2 he
  refine ⟨(k * extendFrameUnitary σ a R g)⁻¹, ?_⟩
  change k.val ((extendFrameUnitary σ a R g).val (frameExtension R v)) = p
  rw [extendFrameUnitary_extension,hg]
  have hw : frameExtension R ((0,1,c) : B × B × B) = (0,1,C) := by
    simp [frameExtension,C]
    rfl
  rw [hw]
  exact frameChartIsometry_apply τ A p.1 hu.unit hτ C p.2.2 he

end Extension

local notation "A" => ℝ ⊗[ℚ] B
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : MeasurableSpace Aˣ := borel _
private local instance : BorelSpace Aˣ := ⟨rfl⟩

include ha hdiv in
/-- The real orbit of the representative has full measure in the real fiber. -/
theorem ae_realFrameOrbit (dx : Measure A) (dw : Measure σ.realSkew) (dy : Measure Aˣ) :
    ∀ᵐ p ∂frameMeasure σ a dx dw dy i, ∃ g : extendedFrameUnitary σ a ℝ,
      g.val.symm (frameExtension ℝ (frameRepresentative σ a i).val) = p :=
  (ae_frameMeasure σ a dx dw dy i).mono fun p hp =>
    exists_extendedFrameUnitary_of_middle σ a ha hdiv i ℝ p hp.1 hp.2

end Langlands.Global.WeilSiegel

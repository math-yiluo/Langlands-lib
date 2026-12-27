import Langlands.Group.UnitaryCharacterExtension
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Sign detection for real cocycles of diagonalizable groups -/

noncomputable section
open scoped ComplexConjugate Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.RealPhase

/-- Conjugation on the values of a geometric character. -/
def bar : ℂˣ →* ℂˣ := Units.map (starRingEnd ℂ).toMonoidHom

/-- The circle component of a nonzero character value. -/
def phase : ℂˣ →* Circle where
  toFun z := ⟨(z : ℂ) / (‖(z : ℂ)‖ : ℂ), by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self]
    exact norm_ne_zero_iff.mpr z.ne_zero⟩
  map_one' := Subtype.ext (by simp)
  map_mul' z w := Subtype.ext (by
    change (↑(z * w) : ℂ) / (‖(↑(z * w) : ℂ)‖ : ℂ) =
      (z : ℂ) / (‖(z : ℂ)‖ : ℂ) * ((w : ℂ) / (‖(w : ℂ)‖ : ℂ))
    rw [Units.val_mul, norm_mul, Complex.ofReal_mul, div_mul_div_comm])

private def radius : ℂˣ →* ℂˣ := MonoidHom.mk'
  (fun z => Units.mk0 (Real.sqrt ‖(z : ℂ)‖ : ℂ)
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (norm_pos_iff.mpr z.ne_zero)).ne'))
  (by
    intro z w
    apply Units.ext
    simp only [Units.val_mul, Units.val_mk0, norm_mul, Real.sqrt_mul (norm_nonneg _),
      Complex.ofReal_mul])

theorem bar_circle (u : Circle) : bar (Circle.toUnits u) = (Circle.toUnits u)⁻¹ :=
  Units.ext (Circle.coe_inv_eq_conj u).symm

theorem phase_bar (z : ℂˣ) : phase (bar z) = (phase z)⁻¹ := by
  apply Subtype.ext
  rw [Circle.coe_inv_eq_conj]
  change conj (z : ℂ) / (‖conj (z : ℂ)‖ : ℂ) = conj ((z : ℂ) / (‖(z : ℂ)‖ : ℂ))
  rw [map_div₀, Complex.conj_ofReal, Complex.norm_conj]

private theorem bar_radius (z : ℂˣ) : bar (radius z) = radius z :=
  Units.ext (Complex.conj_ofReal _)

private theorem radius_bar (z : ℂˣ) : radius (bar z) = radius z := by
  apply Units.ext
  change (Real.sqrt ‖conj (z : ℂ)‖ : ℂ) = (Real.sqrt ‖(z : ℂ)‖ : ℂ)
  rw [Complex.norm_conj]

private theorem polar (z : ℂˣ) : z = radius z * radius z * Circle.toUnits (phase z) := by
  apply Units.ext
  change (z : ℂ) = (Real.sqrt ‖(z : ℂ)‖ : ℂ) * (Real.sqrt ‖(z : ℂ)‖ : ℂ) *
    ((z : ℂ) / (‖(z : ℂ)‖ : ℂ))
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (norm_nonneg _), mul_div_cancel₀]
  exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr z.ne_zero)

variable {M : Type*} [CommGroup M]

private theorem factor (n : M →* M) (v : M →* Circle) (hv : ∀ x, n x = 1 → v x = 1) :
    ∃ u : M →* Circle, ∀ x, u (n x) = v x := by
  have eq (x y : M) (h : n x = n y) : v x = v y := by
    have h' := hv (x / y) (by rw [map_div, h, div_self'])
    rwa [map_div, div_eq_one] at h'
  choose t ht using fun x : n.range => x.property
  let f : n.range →* Circle := MonoidHom.mk' (fun x => v (t x)) (by
    intro x y
    rw [← map_mul]
    exact eq _ _ (by rw [ht, map_mul, ht, ht]; rfl))
  obtain ⟨u, hu⟩ := Langlands.Group.UnitaryCharacterExtension.exists_circle_extension n.range f
  exact ⟨u, fun x => (hu ⟨n x, x, rfl⟩).trans (eq _ _ (ht _))⟩

/-- A representative for the trivial cohomology class, evaluated at the
nonidentity real Galois element in geometric character coordinates. -/
def IsBoundary (τ : M →* M) (c : M →* ℂˣ) : Prop :=
  ∃ b : M →* ℂˣ, ∀ x, b x = c x * bar (b (τ x))

variable {τ : M →* M} {c : M →* ℂˣ}

theorem IsBoundary.trivial (h : IsBoundary τ c) (x : M) (hx : τ x = x⁻¹) :
    phase (c x) = 1 := by
  obtain ⟨b, hb⟩ := h
  have e := congrArg phase (hb x)
  rw [map_mul, phase_bar, hx, map_inv, map_inv, inv_inv] at e
  exact mul_right_cancel (e.symm.trans (one_mul _).symm)

theorem boundary_iff (hc : ∀ x, bar (c (τ x)) = (c x)⁻¹) :
    IsBoundary τ c ↔ ∀ x, τ x = x⁻¹ → phase (c x) = 1 := by
  refine ⟨IsBoundary.trivial, fun h => ?_⟩
  let n : M →* M := MonoidHom.id M * τ
  obtain ⟨u, hu⟩ := factor n (phase.comp c) (fun x hx => h x (eq_inv_of_mul_eq_one_right hx))
  refine ⟨radius.comp c * Circle.toUnits.comp u, fun x => ?_⟩
  have hr : radius (c (τ x)) = (radius (c x))⁻¹ := by
    rw [← radius_bar, hc, map_inv]
  have he : u x * u (τ x) = phase (c x) := by
    rw [← map_mul]
    exact hu x
  change radius (c x) * Circle.toUnits (u x) =
    c x * bar (radius (c (τ x)) * Circle.toUnits (u (τ x)))
  rw [map_mul, bar_radius, bar_circle, hr]
  conv => rhs; lhs; rw [polar (c x), ← he, map_mul]
  calc
    _ = radius (c x) * Circle.toUnits (u x) *
        (radius (c x) * (radius (c x))⁻¹) *
        (Circle.toUnits (u (τ x)) * (Circle.toUnits (u (τ x)))⁻¹) := by
          rw [mul_inv_cancel, mul_inv_cancel, mul_one, mul_one]
    _ = _ := by ac_rfl

theorem phase_sign (hc : ∀ x, bar (c (τ x)) = (c x)⁻¹) (x : M) (hx : τ x = x⁻¹) :
    Circle.toUnits (phase (c x)) = 1 ∨ Circle.toUnits (phase (c x)) = -1 := by
  have e := congrArg phase (hc x)
  rw [phase_bar, hx, map_inv, map_inv, inv_inv] at e
  have hs : ((phase (c x) : Circle) : ℂ) ^ 2 = 1 := by
    rw [pow_two, ← Circle.coe_mul, show phase (c x) * phase (c x) = 1 by
      conv => rhs; rw [← mul_inv_cancel (phase (c x)), ← e]]
    rfl
  exact (sq_eq_one_iff.mp hs).imp (fun h => Units.ext h) (fun h => Units.ext h)

end Langlands.Endoscopy.GeometricTransfer.RealPhase

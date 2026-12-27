import Langlands.Endoscopy.GeometricTransfer.KRealArrow

/-! # Square roots adapted to the logarithms of torus points -/

noncomputable section
set_option autoImplicit false
open scoped ComplexConjugate
namespace Langlands.Endoscopy.GeometricTransfer.RealPhase

private def positiveRoot : ℂˣ →* ℂˣ := MonoidHom.mk'
  (fun z => Units.mk0 (Real.sqrt ‖(z : ℂ)‖ : ℂ)
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (norm_pos_iff.mpr z.ne_zero)).ne')) (by
    intro z w
    apply Units.ext
    simp only [Units.val_mul, Units.val_mk0, norm_mul, Real.sqrt_mul (norm_nonneg _),
      Complex.ofReal_mul])

private def halfPeriod : Multiplicative ℝ →* ℂˣ :=
  MonoidHom.mk' (fun f => Circle.toUnits (period (Multiplicative.ofAdd (f.toAdd / 2)))) (by
    intro f g
    rw [toAdd_mul, add_div, ofAdd_add, map_mul, map_mul])

private theorem halfPeriod_sign {q : ℤ} (f : Multiplicative ℝ) (h : f.toAdd = (q : ℝ)) :
    halfPeriod f = (-1 : ℂˣ) ^ q := by
  apply period_half (r := Multiplicative.ofAdd (f.toAdd / 2))
  change 2 * (f.toAdd / 2) = _
  rw [h]; ring

/-- The positive square root of the modulus times the exponential of half
of a specified logarithm of the phase. -/
def polarLift (z : ℂˣ) (f : Multiplicative ℝ) : ℂˣ := positiveRoot z * halfPeriod f

theorem polarLift_mul (z w : ℂˣ) (f g : Multiplicative ℝ) :
    polarLift (z * w) (f * g) = polarLift z f * polarLift w g := by
  simp only [polarLift, map_mul, mul_mul_mul_comm (positiveRoot z) (positiveRoot w)]

theorem polarLift_div (z w : ℂˣ) (f g : Multiplicative ℝ) :
    polarLift (z / w) (f / g) = polarLift z f / polarLift w g := by
  rw [polarLift, polarLift, polarLift, map_div, map_div, div_mul_div_comm]

theorem polarLift_bar (z : ℂˣ) (f : Multiplicative ℝ) :
    polarLift (bar z) f⁻¹ = bar (polarLift z f) := by
  have he : positiveRoot (bar z) = bar (positiveRoot z) := by
    apply Units.ext
    change (Real.sqrt ‖conj (z : ℂ)‖ : ℂ) = conj (Real.sqrt ‖(z : ℂ)‖ : ℂ)
    rw [Complex.norm_conj, Complex.conj_ofReal]
  rw [polarLift, polarLift, he, map_inv, map_mul]
  exact congrArg (bar (positiveRoot z) * ·) (bar_circle _).symm

theorem polarLift_square {z : ℂˣ} {f : Multiplicative ℝ} (h : period f = phase z) :
    polarLift z f * polarLift z f = z := by
  have e : halfPeriod f * halfPeriod f = Circle.toUnits (phase z) := by
    change Circle.toUnits (period (Multiplicative.ofAdd (f.toAdd / 2))) *
      Circle.toUnits (period (Multiplicative.ofAdd (f.toAdd / 2))) = _
    rw [← map_mul, ← map_mul, ← ofAdd_add, add_halves]
    exact congrArg Circle.toUnits h
  rw [polarLift, mul_mul_mul_comm, e]
  apply Units.ext
  change (Real.sqrt ‖(z : ℂ)‖ : ℂ) * (Real.sqrt ‖(z : ℂ)‖ : ℂ) *
    ((z : ℂ) / (‖(z : ℂ)‖ : ℂ)) = (z : ℂ)
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (norm_nonneg _), mul_div_cancel₀]
  exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr z.ne_zero)

variable {M N : Type} [CommGroup M] [CommGroup N]

/-- The sign point determined by an integral linear form. -/
def signPoint (q : ZForm M) : M →* ℂˣ := (zPower (-1 : ℂˣ)).comp q

theorem polarLift_integral (q : ZForm M) (m : M) :
    polarLift 1 (integral q m) = signPoint q m := by
  rw [polarLift, map_one, one_mul]
  exact halfPeriod_sign _ (integral_apply q m)

def halfPoint (a : M →* ℂˣ) (f : RForm M) : M →* ℂˣ :=
  MonoidHom.mk' (fun m => polarLift (a m) (f m)) (by
    intro m n; rw [map_mul, map_mul, polarLift_mul])

theorem halfPoint_comp (a : M →* ℂˣ) (f : RForm M) (p : N →* M) :
    halfPoint (a.comp p) (f.comp p) = (halfPoint a f).comp p := rfl

theorem halfPoint_mul (a b : M →* ℂˣ) (f g : RForm M) :
    halfPoint (a * b) (f * g) = halfPoint a f * halfPoint b g :=
  MonoidHom.ext fun m => polarLift_mul (a m) (b m) (f m) (g m)

theorem halfPoint_change (a : M →* ℂˣ) (f : RForm M) (q : ZForm M) :
    halfPoint a (f * integral q) = halfPoint a f * signPoint q := by
  apply MonoidHom.ext
  intro m
  change polarLift (a m) (f m * integral q m) = polarLift (a m) (f m) * signPoint q m
  rw [← polarLift_integral, ← polarLift_mul, mul_one]

theorem contract_change [Module.Free ℤ (Additive M)] [Module.Finite ℤ (Additive M)]
    (c : ℂˣ →* ComplexDual M) (a : M →* ℂˣ) (f : RForm M) (q : ZForm M) :
    contract c (halfPoint a (f * integral q)) = contract c (halfPoint a f) * c (-1) q := by
  rw [halfPoint_change, map_mul, signPoint, contract_power]

end Langlands.Endoscopy.GeometricTransfer.RealPhase

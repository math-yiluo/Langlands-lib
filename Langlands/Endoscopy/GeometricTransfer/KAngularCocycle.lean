import Langlands.Endoscopy.GeometricTransfer.KRealArrow

/-! # Lifting a sign at the real Weil generator to a continuous torus cocycle -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.RealPhase
open Langlands.Weil.Archimedean
local notation "ω" => RealWeil.j
local notation "ι" => RealWeil.ofComplex
variable {M N : Type} [CommGroup M] [CommGroup N]

/-- A cocharacter of the dual torus evaluated on the unit circle component. -/
def angularPoint (m : M) : ℂˣ →* ComplexDual M := MonoidHom.mk' (fun z =>
  MonoidHom.mk' (fun q : ZForm M => (Circle.toUnits (phase z)) ^ (q m).toAdd) (by
    intro q t; rw [MonoidHom.mul_apply, toAdd_mul, zpow_add])) (by
  intro z w
  apply MonoidHom.ext
  intro q
  change Circle.toUnits (phase (z * w)) ^ (q m).toAdd =
    Circle.toUnits (phase z) ^ (q m).toAdd * Circle.toUnits (phase w) ^ (q m).toAdd
  rw [map_mul, map_mul, mul_zpow])

theorem angularPoint_star (m : M) (z : ℂˣ) : angularPoint m (star z) = (angularPoint m z)⁻¹ := by
  have e : star z = bar z := Units.ext rfl
  apply MonoidHom.ext
  intro q
  change Circle.toUnits (phase (star z)) ^ (q m).toAdd = (Circle.toUnits (phase z) ^ (q m).toAdd)⁻¹
  rw [e, phase_bar, map_inv, inv_zpow]

theorem angularPoint_neg_one (m : M) : angularPoint m (-1) = minusOne m := by
  have e : Circle.toUnits (phase (-1)) = -1 := by
    apply Units.ext
    change ((↑(-1 : ℂˣ) : ℂ) / (‖(↑(-1 : ℂˣ) : ℂ)‖ : ℂ)) = (↑(-1 : ℂˣ) : ℂ)
    simp
  apply MonoidHom.ext
  intro q
  change Circle.toUnits (phase (-1)) ^ (q m).toAdd = (-1 : ℂˣ) ^ (q m).toAdd
  rw [e]

theorem continuous_angularPoint (m : M) (q : ZForm M) :
    Continuous fun z => angularPoint m z q := by
  have h : Continuous fun z : ℂˣ => Circle.toUnits (phase z) := by
    apply Units.isEmbedding_val₀.continuous_iff.mpr
    change Continuous fun z : ℂˣ => (z : ℂ) / (‖(z : ℂ)‖ : ℂ)
    exact Units.continuous_val.div (Complex.continuous_ofReal.comp Units.continuous_val.norm)
      (fun z => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr z.ne_zero))
  exact h.zpow (q m).toAdd

theorem angularPoint_map (p : M →* N) (m : M) (z : ℂˣ) :
    dualMap p (angularPoint m z) = angularPoint (p m) z := rfl

theorem weil_cases (w : RealWeil) : ∃ z : ℂˣ, w = ι z ∨ w = ι z * ω := by
  obtain ⟨z, b⟩ := w
  refine ⟨z, ?_⟩
  cases b
  · exact Or.inl rfl
  · right
    apply RealWeil.ext
    · change z = z * 1 * 1
      rw [mul_one, mul_one]
    · rfl

namespace Characters
variable (C : Characters M) (m : M)

/-- Angular character with exponent `m − τm`, in multiplicative notation. -/
def angularDifference : ℂˣ →* ComplexDual M := angularPoint m / angularPoint (C.τ m)

theorem angularDifference_star (z : ℂˣ) :
    C.angularDifference m (star z) = C.dualAction ω (C.angularDifference m z) := by
  rw [dualAction_j, angularDifference, MonoidHom.div_apply, MonoidHom.div_apply, map_div,
    angularPoint_map, angularPoint_map, C.involutive, angularPoint_star, angularPoint_star]
  exact inv_div_inv (angularPoint m z) (angularPoint (C.τ m) z)

theorem angularDifference_neg_one : C.angularDifference m (-1) =
    minusOne m * C.dualAction ω (minusOne m) := by
  rw [dualAction_j, angularDifference, MonoidHom.div_apply, angularPoint_neg_one,
    angularPoint_neg_one, div_eq_mul_inv]
  exact congrArg (minusOne m * ·) ((map_inv minusOne (C.τ m)).symm.trans (minusOne_inv _))

/-- The continuous Weil cochain with angular exponent `m − τm` and value `m(-1)` at `j`. -/
def weilLift (w : RealWeil) : ComplexDual M := C.angularDifference m w.complexPart *
    (if w.parity then minusOne m else 1)

theorem weilLift_continuous (q : ZForm M) : Continuous fun w => C.weilLift m w q := by
  have h : Continuous fun b : Bool => (if b then minusOne m else 1) q := continuous_of_discreteTopology
  exact (((continuous_angularPoint m q).div' (continuous_angularPoint (C.τ m) q)).comp
    RealWeil.continuous_complexPart).mul (h.comp RealWeil.continuous_parity)

theorem weilLift_complex (z : ℂˣ) : C.weilLift m (ι z) = C.angularDifference m z :=
  mul_one (C.angularDifference m z)

theorem weilLift_j : C.weilLift m ω = minusOne m := by
  change C.angularDifference m 1 * minusOne m = _
  rw [map_one]
  exact one_mul (minusOne m)

theorem weilLift_odd (z : ℂˣ) : C.weilLift m (ι z * ω) = C.angularDifference m z * minusOne m := by
  change C.angularDifference m (z * 1 * 1) * minusOne m = _
  rw [mul_one, mul_one]

theorem weilLift_cocycle (w v : RealWeil) :
    C.weilLift m (w * v) = C.weilLift m w * C.dualAction w (C.weilLift m v) := by
  obtain ⟨z, rfl | rfl⟩ := weil_cases w <;> obtain ⟨t, rfl | rfl⟩ := weil_cases v
  · rw [← map_mul, weilLift_complex, map_mul, weilLift_complex, weilLift_complex,
      dualAction_complex, MulAut.one_apply]
  · rw [← mul_assoc, ← map_mul, weilLift_odd, map_mul, weilLift_complex, weilLift_odd,
      dualAction_complex, MulAut.one_apply]
    exact mul_assoc (C.angularDifference m z) (C.angularDifference m t) (minusOne m)
  · rw [mul_assoc, RealWeil.j_mul_ofComplex, ← mul_assoc, ← map_mul, weilLift_odd,
      map_mul, angularDifference_star, weilLift_odd, weilLift_complex, map_mul C.dualAction,
      dualAction_complex, one_mul]
    exact mul_right_comm (C.angularDifference m z) (C.dualAction ω (C.angularDifference m t)) (minusOne m)
  · rw [← mul_assoc, mul_assoc (ι z) ω, RealWeil.j_mul_ofComplex, ← mul_assoc, ← map_mul,
      mul_assoc, RealWeil.j_sq, ← map_mul, weilLift_complex, map_mul, map_mul,
      angularDifference_star, angularDifference_neg_one, weilLift_odd, weilLift_odd,
      map_mul C.dualAction, dualAction_complex, one_mul, map_mul]
    exact mul_mul_mul_comm (C.angularDifference m z) (C.dualAction ω (C.angularDifference m t))
      (minusOne m) (C.dualAction ω (minusOne m))

end Characters
end Langlands.Endoscopy.GeometricTransfer.RealPhase

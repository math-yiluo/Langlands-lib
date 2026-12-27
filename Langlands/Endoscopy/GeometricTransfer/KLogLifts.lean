import Langlands.Endoscopy.GeometricTransfer.KCharacterPresentation
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Algebra.Module.Projective

/-! # Lifting the phase of a point to the real dual lattice -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.RealPhase
open Multiplicative
open scoped Real

/-- Exponential with period one. -/
def period : Multiplicative ℝ →* Circle := MonoidHom.mk'
  (fun t => Circle.exp (t.toAdd * (2 * π))) (by
    intro s t; rw [toAdd_mul, add_mul, Circle.exp_add])

theorem period_surjective : Function.Surjective period := by
  intro u
  obtain ⟨r, hr⟩ := Circle.exp_surjective u
  refine ⟨ofAdd (r / (2 * π)), ?_⟩
  change Circle.exp (r / (2 * π) * (2 * π)) = u
  rwa [div_mul_cancel₀ _ Real.two_pi_pos.ne']

theorem period_one (r : Multiplicative ℝ) : period r = 1 ↔ ∃ n : ℤ, r.toAdd = (n : ℝ) := by
  change Circle.exp _ = 1 ↔ _
  simp only [Circle.exp_eq_one, mul_left_inj' Real.two_pi_pos.ne']

theorem period_half {r : Multiplicative ℝ} {n : ℤ} (h : 2 * r.toAdd = (n : ℝ)) :
    Circle.toUnits (period r) = (-1 : ℂˣ) ^ n := by
  apply Units.ext
  change (Circle.exp (r.toAdd * (2 * π)) : ℂ) = _
  rw [show r.toAdd * (2 * π) = (n : ℝ) * π by rw [← h]; ring,
    Circle.coe_exp, Complex.ofReal_mul, Complex.ofReal_intCast, mul_assoc,
    Complex.exp_int_mul, Complex.exp_pi_mul_I, Units.val_zpow_eq_zpow_val]
  rfl

abbrev ZForm (M : Type) [CommGroup M] := M →* Multiplicative ℤ
abbrev RForm (M : Type) [CommGroup M] := M →* Multiplicative ℝ

variable {M : Type} [CommGroup M]

/-- An integral form regarded as a real form. -/
def integral : ZForm M →* RForm M := MonoidHom.mk'
  (fun q => (Int.castAddHom ℝ).toMultiplicative.comp q) (by
    intro q q'; apply MonoidHom.ext; intro m
    exact map_mul (Int.castAddHom ℝ).toMultiplicative _ _)

theorem integral_apply (q : ZForm M) (m : M) : (integral q m).toAdd = ((q m).toAdd : ℝ) := rfl

theorem integral_injective : Function.Injective (integral (M := M)) := by
  intro q t h
  apply MonoidHom.ext
  intro m
  apply toAdd.injective
  exact Int.cast_injective (α := ℝ) (congrArg toAdd (DFunLike.congr_fun h m))

theorem period_integral (q : ZForm M) (m : M) : period (integral q m) = 1 :=
  (period_one _).mpr ⟨(q m).toAdd, rfl⟩

theorem integral_comp {N : Type} [CommGroup N] (q : ZForm M) (i : N →* M) :
    integral (q.comp i) = (integral q).comp i := rfl

theorem period_sign (r : Multiplicative ℝ) (q : ZForm M) (m : M)
    (h : r * r = integral q m) : Circle.toUnits (period r) = (-1 : ℂˣ) ^ (q m).toAdd := by
  apply period_half
  rw [two_mul, ← toAdd_mul, h, integral_apply]

theorem exists_integral (f : RForm M) (h : ∀ m, period (f m) = 1) :
    ∃ q : ZForm M, integral q = f := by
  choose q hq using fun m => (period_one _).mp (h m)
  let z : ZForm M := MonoidHom.mk' (fun m => ofAdd (q m)) (by
    intro x y
    apply toAdd.injective
    change q (x * y) = q x + q y
    apply Int.cast_injective (α := ℝ)
    rw [Int.cast_add, ← hq, ← hq, ← hq, map_mul, toAdd_mul])
  exact ⟨z, MonoidHom.ext fun m => toAdd.injective (hq m).symm⟩

theorem log_difference {f g : RForm M} (h : ∀ x, period (g x) = period (f x)) :
    ∃ q : ZForm M, g = f * integral q := by
  obtain ⟨q, hq⟩ := exists_integral (g / f) (fun x => by
    rw [MonoidHom.div_apply, map_div, h, div_self'])
  exact ⟨q, by rw [hq, mul_div_cancel]⟩

theorem exists_log [Module.Free ℤ (Additive M)] (a : M →* ℂˣ) :
    ∃ f : RForm M, ∀ m, period (f m) = phase (a m) := by
  let e := period.toAdditive.toIntLinearMap
  let g := (phase.comp a).toAdditive.toIntLinearMap
  have he : Function.Surjective e := by
    intro u
    obtain ⟨r, hr⟩ := period_surjective u.toMul
    exact ⟨Additive.ofMul r, congrArg Additive.ofMul hr⟩
  obtain ⟨l, hl⟩ := Module.projective_lifting_property e g he
  refine ⟨MonoidHom.mk' (fun m => (l (Additive.ofMul m)).toMul) ?_, ?_⟩
  · intro m n
    exact congrArg Additive.toMul (map_add l (Additive.ofMul m) (Additive.ofMul n))
  · intro m
    exact congrArg Additive.toMul (LinearMap.congr_fun hl (Additive.ofMul m))

end Langlands.Endoscopy.GeometricTransfer.RealPhase

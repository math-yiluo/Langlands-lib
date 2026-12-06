import Langlands.Automorphic.CuspidalAdmissible.CentralEigen
import Langlands.Representation.Archimedean.ExteriorPowerCircleWeights
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! # The differential of a circle representation and its weights -/

noncomputable section

open Module

set_option autoImplicit false

namespace Langlands.Archimedean

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {ρ : Representation ℂ Circle V} {A : Module.End ℂ V}

/-- Along `Circle.exp`, the derivative at the identity of every scalar orbit
coefficient is given by `I • A`. -/
def HasCircleDifferential (ρ : Representation ℂ Circle V) (A : Module.End ℂ V) : Prop :=
  ∀ (v : V) (ℓ : Module.Dual ℂ V),
    HasDerivAt (fun t : ℝ => ℓ (ρ (Circle.exp t) v)) (ℓ (Complex.I • A v)) 0

theorem HasCircleDifferential.hasDerivAt (hρ : HasCircleDifferential ρ A)
    (v : V) (ℓ : Module.Dual ℂ V) (s : ℝ) :
    HasDerivAt (fun t : ℝ => ℓ (ρ (Circle.exp t) v))
      (ℓ (ρ (Circle.exp s) (Complex.I • A v))) s := by
  have h := hρ v (ℓ.comp (ρ (Circle.exp s)))
  have hshift := HasDerivAt.comp_sub_const s s (by simpa only [sub_self] using h)
  refine hshift.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  change ℓ (ρ (Circle.exp t) v) = ℓ (ρ (Circle.exp s) (ρ (Circle.exp (t - s)) v))
  rw [← Module.End.mul_apply, ← map_mul, ← Circle.exp_add, show s + (t - s) = t by ring]

/-- On an eigenvector of the normalized differential, the exponential circle
action is multiplication by the exponential of its eigenvalue times `I`. -/
theorem HasCircleDifferential.apply_exp_of_eigen (hρ : HasCircleDifferential ρ A)
    {v : V} {a : ℂ} (hv : A v = a • v) (t : ℝ) :
    ρ (Circle.exp t) v = Complex.exp (Complex.I * a * t) • v := by
  have he (ℓ : Module.Dual ℂ V) :
      ℓ (ρ (Circle.exp t) v) = ℓ (Complex.exp (Complex.I * a * t) • v) := by
    have hd (s : ℝ) := hρ.hasDerivAt v ℓ s
    simp only [hv, smul_smul, map_smul, smul_eq_mul] at hd
    have h := Langlands.Automorphic.OperatorRealization.eq_exp_mul_of_hasDerivAt hd t
    simpa only [Circle.exp_zero, map_one, Module.End.one_apply, map_smul, smul_eq_mul] using h
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro ℓ
  rw [map_sub, he ℓ, sub_self]

/-- Periodicity forces the eigenvalues of the normalized differential to be integers. -/
theorem HasCircleDifferential.exists_int_of_eigen (hρ : HasCircleDifferential ρ A)
    {v : V} (hv : v ≠ 0) {a : ℂ} (ha : A v = a • v) :
    ∃ m : ℤ, a = (m : ℂ) := by
  have h := hρ.apply_exp_of_eigen ha (2 * Real.pi)
  rw [Circle.exp_two_pi, map_one, Module.End.one_apply] at h
  have he : Complex.exp (Complex.I * a * (2 * Real.pi : ℝ)) = 1 := by
    obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_ne_zero ℂ hv
    apply mul_right_cancel₀ hℓ
    simpa only [map_smul, smul_eq_mul, one_mul] using congrArg ℓ h.symm
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp he
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  refine ⟨m, mul_left_cancel₀ hpi ?_⟩
  push_cast at hm
  linear_combination hm

private theorem exp_int_weight (t : ℝ) (m : ℤ) :
    (Circle.exp t : ℂ) ^ m = Complex.exp (Complex.I * (m : ℂ) * t) := by
  rw [Circle.coe_exp, ← Complex.exp_int_mul]
  congr 1
  ring

/-- The weight `m` space of the circle is the normalized differential
eigenspace of eigenvalue `m`. -/
theorem HasCircleDifferential.circleWeightSpace_eq_eigenspace (hρ : HasCircleDifferential ρ A)
    (m : ℤ) :
    circleWeightSpace (fun z => ρ z) m = A.eigenspace (m : ℂ) := by
  ext v
  rw [mem_circleWeightSpace, Module.End.mem_eigenspace_iff]
  constructor
  · intro hv
    have he (ℓ : Module.Dual ℂ V) : ℓ (Complex.I • A v) = ℓ (Complex.I • ((m : ℂ) • v)) := by
      have hd : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (m : ℂ) * t) * ℓ v)
          (ℓ (Complex.I • ((m : ℂ) • v))) 0 := by
        have h := ((((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul
          (Complex.I * (m : ℂ))).cexp).mul_const (ℓ v)
        simpa [map_smul, smul_eq_mul, mul_assoc] using h
      refine (hρ v ℓ).unique (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_))
      change ℓ (ρ (Circle.exp t) v) = Complex.exp (Complex.I * (m : ℂ) * t) * ℓ v
      rw [hv, exp_int_weight, map_smul, smul_eq_mul]
    apply smul_right_injective V Complex.I_ne_zero
    rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
    intro ℓ
    rw [map_sub, he ℓ, sub_self]
  · intro hv z
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    rw [hρ.apply_exp_of_eigen hv, exp_int_weight]

end Langlands.Archimedean

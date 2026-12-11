import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.UnitInterval

/-! # Linear integral equations on the unit interval -/

noncomputable section

set_option autoImplicit false

open Set intervalIntegral
open scoped unitInterval

namespace Langlands.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E]

private def pathIntegrand (B : C(I, E →L[ℂ] E)) (f : C(I, E)) (s : ℝ) : E :=
  let t := projIcc (0 : ℝ) 1 zero_le_one s
  B t (f t)

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
private theorem continuous_pathIntegrand (B : C(I, E →L[ℂ] E)) (f : C(I, E)) :
    Continuous (pathIntegrand B f) :=
  (B.continuous.clm_apply f.continuous).comp continuous_projIcc

private def pathIntegral (B : C(I, E →L[ℂ] E)) (f : C(I, E)) : C(I, E) :=
  ⟨fun t => ∫ s in (0 : ℝ)..(t : ℝ), pathIntegrand B f s,
    (continuous_primitive
      (fun a b => (continuous_pathIntegrand B f).intervalIntegrable a b) 0).comp
        continuous_subtype_val⟩

omit [IsScalarTower ℝ ℂ E] in
private theorem norm_pathIntegral_le (B : C(I, E →L[ℂ] E)) (f : C(I, E)) (t : I)
    {K : ℝ} (n : ℕ) (hf : ∀ s : I, ‖f s‖ ≤ K * (s : ℝ) ^ n) :
    ‖pathIntegral B f t‖ ≤ ‖B‖ * K * (t : ℝ) ^ (n + 1) / (n + 1) := by
  have hg : Continuous (fun s : ℝ => (‖B‖ * K) * s ^ n) := by fun_prop
  calc
    ‖pathIntegral B f t‖ ≤ ∫ s in (0 : ℝ)..(t : ℝ), ‖pathIntegrand B f s‖ :=
      norm_integral_le_integral_norm t.property.1
    _ ≤ ∫ s in (0 : ℝ)..(t : ℝ), (‖B‖ * K) * s ^ n := by
      refine integral_mono_on t.property.1
        ((continuous_pathIntegrand B f).norm.intervalIntegrable _ _)
        (hg.intervalIntegrable _ _) fun s hs => ?_
      have hs' : s ∈ I := ⟨hs.1, hs.2.trans t.property.2⟩
      rw [pathIntegrand, projIcc_of_mem _ hs']
      calc
        ‖B ⟨s, hs'⟩ (f ⟨s, hs'⟩)‖ ≤ ‖B ⟨s, hs'⟩‖ * ‖f ⟨s, hs'⟩‖ :=
          (B ⟨s, hs'⟩).le_opNorm _
        _ ≤ ‖B‖ * (K * s ^ n) :=
          mul_le_mul (B.norm_coe_le_norm _) (hf ⟨s, hs'⟩) (norm_nonneg _)
            (norm_nonneg B)
        _ = _ := (mul_assoc _ _ _).symm
    _ = _ := by
      rw [integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero,
        mul_div_assoc]

/-- The integration operator `f ↦ (t ↦ ∫₀ᵗ B(s) f(s) ds)`, bilinear in the two paths. -/
def linearPathIntegral : C(I, E →L[ℂ] E) →L[ℂ] C(I, E) →L[ℂ] C(I, E) := by
  let L : C(I, E →L[ℂ] E) →ₗ[ℂ] C(I, E) →ₗ[ℂ] C(I, E) :=
    { toFun := fun B =>
        { toFun := pathIntegral B
          map_add' := fun f g => by
            ext t
            change (∫ s in (0 : ℝ)..(t : ℝ), pathIntegrand B (f + g) s) =
              (∫ s in (0 : ℝ)..(t : ℝ), pathIntegrand B f s) +
              ∫ s in (0 : ℝ)..(t : ℝ), pathIntegrand B g s
            simpa only [pathIntegrand, ContinuousMap.add_apply, map_add] using
              integral_add ((continuous_pathIntegrand B f).intervalIntegrable 0 t)
                ((continuous_pathIntegrand B g).intervalIntegrable 0 t)
          map_smul' := fun c f => by
            ext t
            change (∫ s in (0 : ℝ)..(t : ℝ), pathIntegrand B (c • f) s) =
              c • ∫ s in (0 : ℝ)..(t : ℝ), pathIntegrand B f s
            simp only [pathIntegrand, ContinuousMap.smul_apply, map_smul, integral_smul] }
      map_add' := fun B D => by
        ext f t
        change (∫ s in (0 : ℝ)..(t : ℝ), pathIntegrand (B + D) f s) =
          (∫ s in (0 : ℝ)..(t : ℝ), pathIntegrand B f s) +
          ∫ s in (0 : ℝ)..(t : ℝ), pathIntegrand D f s
        simpa only [pathIntegrand, ContinuousMap.add_apply, add_apply] using
          integral_add ((continuous_pathIntegrand B f).intervalIntegrable 0 t)
            ((continuous_pathIntegrand D f).intervalIntegrable 0 t)
      map_smul' := fun c B => by
        ext f t
        change (∫ s in (0 : ℝ)..(t : ℝ), pathIntegrand (c • B) f s) =
          c • ∫ s in (0 : ℝ)..(t : ℝ), pathIntegrand B f s
        simp only [pathIntegrand, ContinuousMap.smul_apply, smul_apply, integral_smul] }
  refine LinearMap.mkContinuous₂ (σ₁₃ := RingHom.id ℂ) (σ₂₃ := RingHom.id ℂ)
    (E := C(I, E →L[ℂ] E)) (F := C(I, E)) (G := C(I, E)) L 1 fun B f => ?_
  change ‖pathIntegral B f‖ ≤ 1 * ‖B‖ * ‖f‖
  rw [one_mul, ContinuousMap.norm_le _ (by positivity)]
  intro t
  have h := norm_pathIntegral_le B f t (K := ‖f‖) 0
    (fun s => by simpa only [pow_zero, mul_one] using f.norm_coe_le_norm s)
  simp only [Nat.cast_zero, zero_add, pow_one, div_one] at h
  exact h.trans (mul_le_of_le_one_right (by positivity) t.property.2)

theorem linearPathIntegral_apply (B : C(I, E →L[ℂ] E)) (f : C(I, E)) (t : I) :
    linearPathIntegral B f t =
      ∫ s in (0 : ℝ)..(t : ℝ), IccExtend zero_le_one B s (IccExtend zero_le_one f s) :=
  rfl

private theorem norm_linearPathIntegral_pow_apply_le
    (B : C(I, E →L[ℂ] E)) (f : C(I, E)) (n : ℕ) (t : I) :
    ‖((linearPathIntegral B) ^ n) f t‖ ≤ ‖B‖ ^ n / n.factorial * ‖f‖ * (t : ℝ) ^ n := by
  induction n generalizing t with
  | zero =>
    simpa only [pow_zero, one_apply_eq_self, Nat.factorial_zero,
      Nat.cast_one, div_one, one_mul, mul_one] using f.norm_coe_le_norm t
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    have h := norm_pathIntegral_le B (((linearPathIntegral B) ^ n) f) t
      (K := ‖B‖ ^ n / n.factorial * ‖f‖) n ih
    refine h.trans_eq ?_
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    have hn : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    field_simp
    ring

private theorem norm_linearPathIntegral_pow_le (B : C(I, E →L[ℂ] E)) (n : ℕ) :
    ‖linearPathIntegral B ^ n‖ ≤ ‖B‖ ^ n / n.factorial := by
  have hc : 0 ≤ ‖B‖ ^ n / (n.factorial : ℝ) :=
    div_nonneg (pow_nonneg (norm_nonneg B) _) (Nat.cast_nonneg _)
  refine (linearPathIntegral B ^ n).opNorm_le_bound hc fun (f : C(I, E)) => ?_
  apply (ContinuousMap.norm_le _ (mul_nonneg hc (norm_nonneg f))).mpr
  intro t
  exact (norm_linearPathIntegral_pow_apply_le B f n t).trans <|
    mul_le_of_le_one_right (mul_nonneg hc (norm_nonneg f))
      (pow_le_one₀ t.property.1 t.property.2)

private theorem isUnit_one_sub_of_norm_pow_le {A : Type*} [NormedRing A] [CompleteSpace A]
    (T : A) (M : ℝ) (hT : ∀ n : ℕ, ‖T ^ n‖ ≤ M ^ n / n.factorial) : IsUnit (1 - T) := by
  have h : Summable (fun n : ℕ => T ^ n) :=
    Summable.of_norm_bounded (Real.summable_pow_div_factorial M) hT
  exact ⟨⟨1 - T, ∑' n : ℕ, T ^ n, h.one_sub_mul_tsum_pow, h.tsum_pow_mul_one_sub⟩, rfl⟩

variable [CompleteSpace E]

theorem isUnit_one_sub_linearPathIntegral (B : C(I, E →L[ℂ] E)) :
    IsUnit (1 - linearPathIntegral B) := by
  exact isUnit_one_sub_of_norm_pow_le (linearPathIntegral B) ‖B‖
    (norm_linearPathIntegral_pow_le B)

/-- The solution with initial value `v` of the integral equation with coefficient path `B`. -/
def linearPathSolution (B : C(I, E →L[ℂ] E)) (v : E) : C(I, E) :=
  Ring.inverse (1 - linearPathIntegral B) (ContinuousMap.const I v)

theorem eq_linearPathSolution_iff (B : C(I, E →L[ℂ] E)) (v : E) (f : C(I, E)) :
    f = linearPathSolution B v ↔
      f = ContinuousMap.const I v + linearPathIntegral B f := by
  let T := 1 - linearPathIntegral B
  let g := ContinuousMap.const I v
  have hT : IsUnit T := isUnit_one_sub_linearPathIntegral B
  have hcalc :
      f = linearPathSolution B v ↔ T f = g := by
    constructor
    · rintro rfl
      change (T * Ring.inverse T) g = g
      rw [Ring.mul_inverse_cancel _ hT, one_apply_eq_self]
    · intro h
      change f = Ring.inverse T g
      rw [← h]
      change f = (Ring.inverse T * T) f
      rw [Ring.inverse_mul_cancel _ hT, one_apply_eq_self]
  refine hcalc.trans ?_
  change f - linearPathIntegral B f = g ↔ f = g + linearPathIntegral B f
  exact sub_eq_iff_eq_add

theorem differentiable_linearPathSolution (v : E) :
    Differentiable ℂ (fun B : C(I, E →L[ℂ] E) => linearPathSolution B v) := by
  intro B
  let g := ContinuousMap.const I v
  let T (D : C(I, E →L[ℂ] E)) := 1 - linearPathIntegral D
  have hB : DifferentiableAt ℂ (fun D => linearPathIntegral D) B :=
    (linearPathIntegral (E := E)).differentiableAt
  have hT : DifferentiableAt ℂ T B := by
    exact DifferentiableAt.const_sub (𝕜 := ℂ) (f := ⇑(linearPathIntegral (E := E)))
      (x := B) hB (1 : C(I, E) →L[ℂ] C(I, E))
  have hInv : DifferentiableAt ℂ Ring.inverse (T B) :=
    differentiableAt_inverse (𝕜 := ℂ) (R := C(I, E) →L[ℂ] C(I, E)) (x := T B)
      (isUnit_one_sub_linearPathIntegral B)
  have h : DifferentiableAt ℂ (Ring.inverse ∘ T) B :=
    DifferentiableAt.comp (𝕜 := ℂ) (g := Ring.inverse) (f := T) B hInv hT
  let ev := ContinuousLinearMap.apply ℂ (C(I, E)) g
  have hev : DifferentiableAt ℂ ev ((Ring.inverse ∘ T) B) := ev.differentiableAt
  change DifferentiableAt ℂ (ev ∘ (Ring.inverse ∘ T)) B
  exact DifferentiableAt.comp (𝕜 := ℂ) (g := ⇑ev) (f := Ring.inverse ∘ T) B hev h

end Langlands.Analysis

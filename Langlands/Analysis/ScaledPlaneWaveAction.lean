import Langlands.Analysis.CoordinateScalarDifferentialOperator
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Scaled coordinate operators on oscillatory tests -/

noncomputable section

open Function
open scoped ContDiff

set_option autoImplicit false

namespace Langlands.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The unit-modulus plane wave of a real covector. -/
def planeWave (ξ : E →L[ℝ] ℝ) (x : E) : ℂ :=
  Complex.exp (Complex.I * (ξ x : ℂ))

@[simp] theorem norm_planeWave (ξ : E →L[ℝ] ℝ) (x : E) : ‖planeWave ξ x‖ = 1 := by
  simp [planeWave, Complex.norm_exp, Complex.mul_re]

theorem contDiff_planeWave (ξ : E →L[ℝ] ℝ) : ContDiff ℝ ∞ (planeWave ξ) :=
  (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ξ.contDiff)).cexp

theorem fderiv_planeWave_apply (ξ : E →L[ℝ] ℝ) (x v : E) :
    fderiv ℝ (planeWave ξ) x v = Complex.I * (ξ v : ℂ) * planeWave ξ x := by
  have h := ((Complex.ofRealCLM.comp ξ).hasFDerivAt (x := x).const_mul Complex.I).cexp
  rw [show fderiv ℝ (planeWave ξ) x = _ from h.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    smul_eq_mul, planeWave]
  ring

/-- Ordered derivatives of an amplitude after conjugation by a plane wave and
scaling each derivative by `ε`. -/
def scaledPlaneWaveJet (ξ : E →L[ℝ] ℝ) (ε : ℝ) (u : E → ℂ) :
    (k : ℕ) → (Fin k → E) → E → ℂ
  | 0, _ => u
  | k + 1, v => fun x ↦
      (ε : ℂ) * fderiv ℝ (scaledPlaneWaveJet ξ ε u k (Fin.tail v)) x (v 0) +
        Complex.I * (ξ (v 0) : ℂ) * scaledPlaneWaveJet ξ ε u k (Fin.tail v) x

theorem contDiff_scaledPlaneWaveJet (ξ : E →L[ℝ] ℝ) (ε : ℝ) {u : E → ℂ}
    (hu : ContDiff ℝ ∞ u) (k : ℕ) (v : Fin k → E) :
    ContDiff ℝ ∞ (scaledPlaneWaveJet ξ ε u k v) := by
  induction k with
  | zero => exact hu
  | succ k ih =>
    have h := ih (Fin.tail v)
    exact (contDiff_const.mul ((h.fderiv_right (by simp)).clm_apply contDiff_const)).add
      (contDiff_const.mul h)

theorem iteratedFDeriv_planeWave_mul (ξ : E →L[ℝ] ℝ) {ε : ℝ} (hε : ε ≠ 0)
    {u : E → ℂ} (hu : ContDiff ℝ ∞ u) (k : ℕ) (v : Fin k → E) (x : E) :
    iteratedFDeriv ℝ k (fun y ↦ planeWave (ε⁻¹ • ξ) y * u y) x v =
      ((ε : ℂ)⁻¹) ^ k * (planeWave (ε⁻¹ • ξ) x * scaledPlaneWaveJet ξ ε u k v x) := by
  let wave := planeWave (ε⁻¹ • ξ)
  have hw : ContDiff ℝ ∞ wave := contDiff_planeWave _
  change iteratedFDeriv ℝ k (fun y ↦ wave y * u y) x v =
    ((ε : ℂ)⁻¹) ^ k * (wave x * scaledPlaneWaveJet ξ ε u k v x)
  induction k generalizing x with
  | zero => simp [iteratedFDeriv_zero_apply, scaledPlaneWaveJet]
  | succ k ih =>
    let b := scaledPlaneWaveJet ξ ε u k (Fin.tail v)
    have hb : ContDiff ℝ ∞ b := contDiff_scaledPlaneWaveJet ξ ε hu k (Fin.tail v)
    have hderiv := (hw.mul hu).differentiable_iteratedFDeriv (m := k)
      (by exact_mod_cast ENat.natCast_lt_top k) x
    rw [hderiv.iteratedFDeriv_succ_apply_left']
    rw [show (fun y ↦ iteratedFDeriv ℝ k (fun z ↦ wave z * u z) y (Fin.tail v)) =
      (fun y ↦ ((ε : ℂ)⁻¹) ^ k * (wave y * b y)) from funext (ih (Fin.tail v))]
    rw [fderiv_const_mul ((hw.mul hb).differentiable (by simp) x),
      fderiv_fun_mul (hw.differentiable (by simp) x) (hb.differentiable (by simp) x)]
    simp only [smul_apply, add_apply, smul_eq_mul,
      scaledPlaneWaveJet]
    rw [show fderiv ℝ wave x (v 0) =
        Complex.I * (ε : ℂ)⁻¹ * (ξ (v 0) : ℂ) * wave x by
      dsimp only [wave]
      rw [fderiv_planeWave_apply]
      simp only [smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv]
      ring]
    change ((ε : ℂ)⁻¹) ^ k *
        (wave x * fderiv ℝ b x (v 0) +
          b x * (Complex.I * (ε : ℂ)⁻¹ * (ξ (v 0) : ℂ) * wave x)) =
      ((ε : ℂ)⁻¹) ^ (k + 1) *
        (wave x * ((ε : ℂ) * fderiv ℝ b x (v 0) + Complex.I * (ξ (v 0) : ℂ) * b x))
    have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε
    rw [pow_succ]
    field_simp [hε']

theorem scaledPlaneWaveJet_zero (ξ : E →L[ℝ] ℝ) (u : E → ℂ) (k : ℕ) (v : Fin k → E)
    (x : E) :
    scaledPlaneWaveJet ξ 0 u k v x =
      Complex.I ^ k * (∏ j, (ξ (v j) : ℂ)) * u x := by
  induction k with
  | zero => simp [scaledPlaneWaveJet]
  | succ k ih =>
    simp only [scaledPlaneWaveJet, Complex.ofReal_zero, zero_mul, zero_add]
    rw [ih (Fin.tail v), Fin.prod_univ_succ, pow_succ]
    simp only [Fin.tail]
    ring

namespace CoordinateScalarOperator

variable {d r : ℕ} (D : CoordinateScalarOperator E d r)

/-- The normalized action on an amplitude, with an explicit extension to zero
scale. -/
def scaledPlaneWaveAction (ξ : E →L[ℝ] ℝ) (ε : ℝ) (u : E → ℂ) (x : E) : ℂ :=
  ∑ k : Fin (r + 1), ∑ w : Fin k.val → Fin d,
    D.coefficient k w x * (ε : ℂ) ^ (r - k.val) *
      scaledPlaneWaveJet ξ ε u k.val (D.basis ∘ w) x

/-- Multiplying the amplitude action by its wave recovers the original coordinate
action on the oscillatory function, scaled by the highest derivative order. -/
theorem scaledPlaneWaveAction_eq (ξ : E →L[ℝ] ℝ) {ε : ℝ} (hε : ε ≠ 0)
    {u : E → ℂ} (hu : ContDiff ℝ ∞ u) (x : E) :
    planeWave (ε⁻¹ • ξ) x * D.scaledPlaneWaveAction ξ ε u x =
      (ε : ℂ) ^ r * D.action (fun y ↦ planeWave (ε⁻¹ • ξ) y * u y) x := by
  have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε
  simp only [scaledPlaneWaveAction, action, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
  rw [iteratedFDeriv_planeWave_mul ξ hε hu]
  have hpow : (ε : ℂ) ^ r * ((ε : ℂ)⁻¹) ^ k.val = (ε : ℂ) ^ (r - k.val) := by
    calc
      (ε : ℂ) ^ r * ((ε : ℂ)⁻¹) ^ k.val =
          (ε : ℂ) ^ (r - k.val + k.val) * ((ε : ℂ)⁻¹) ^ k.val := by
        rw [Nat.sub_add_cancel (Nat.le_of_lt_succ k.isLt)]
      _ = (ε : ℂ) ^ (r - k.val) := by
        rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hε', one_pow, mul_one]
  rw [← hpow]
  simp only [comp_def]
  ring

/-- At zero scale the amplitude is multiplied by the principal symbol with its
factor of `i` for each derivative. -/
theorem scaledPlaneWaveAction_zero (ξ : E →L[ℝ] ℝ) (u : E → ℂ) (x : E) :
    D.scaledPlaneWaveAction ξ 0 u x = Complex.I ^ r * D.principalSymbol x ξ * u x := by
  unfold scaledPlaneWaveAction
  rw [Finset.sum_eq_single (Fin.last r)]
  · simp only [Fin.val_last, Nat.sub_self, pow_zero, mul_one, scaledPlaneWaveJet_zero,
      comp_apply, principalSymbol, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro w _
    ring
  · intro k _ hne
    have hkr : k.val < r := lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) (fun h ↦ hne (Fin.ext h))
    simp [Nat.sub_ne_zero_of_lt hkr]
  · simp

end CoordinateScalarOperator

end Langlands.Analysis

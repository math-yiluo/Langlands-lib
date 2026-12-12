import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Scalar kernel for a wave equation

The kernel with initial displacement one and initial velocity zero solves
`u'' = a u` for a real parameter `a`. At the spectral parameter
`a = b - 1 / s`, multiplication by `s²` gives joint continuity of the
displacement and its first two time derivatives down to `s = 0`.
-/

noncomputable section

open Filter Function
open scoped NNReal Topology

set_option autoImplicit false

namespace Langlands.Analysis.ScalarWave

/-- The displacement at time `t` with coefficient `a` and initial data `(1, 0)`. -/
def kernel (a t : ℝ) : ℝ :=
  Real.cosh (t * Real.sqrt a) * Real.cos (t * Real.sqrt (-a))

/-- The time derivative of the scalar wave kernel. -/
def velocity (a t : ℝ) : ℝ :=
  Real.sqrt a * Real.sinh (t * Real.sqrt a) - Real.sqrt (-a) * Real.sin (t * Real.sqrt (-a))

theorem kernel_of_nonneg {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    kernel a t = Real.cosh (t * Real.sqrt a) := by
  simp [kernel, Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr ha)]

theorem kernel_of_nonpos {a : ℝ} (ha : a ≤ 0) (t : ℝ) :
    kernel a t = Real.cos (t * Real.sqrt (-a)) := by
  simp [kernel, Real.sqrt_eq_zero_of_nonpos ha]

private theorem velocity_of_nonneg {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    velocity a t = Real.sqrt a * Real.sinh (t * Real.sqrt a) := by
  simp [velocity, Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr ha)]

private theorem velocity_of_nonpos {a : ℝ} (ha : a ≤ 0) (t : ℝ) :
    velocity a t = -(Real.sqrt (-a) * Real.sin (t * Real.sqrt (-a))) := by
  simp [velocity, Real.sqrt_eq_zero_of_nonpos ha]

@[simp] theorem kernel_zero (a : ℝ) : kernel a 0 = 1 := by simp [kernel]

@[simp] theorem velocity_zero (a : ℝ) : velocity a 0 = 0 := by simp [velocity]

@[simp] theorem kernel_neg (a t : ℝ) : kernel a (-t) = kernel a t := by
  simp [kernel, Real.cosh_neg, Real.cos_neg]

theorem continuous_kernel : Continuous (uncurry kernel) := by
  unfold uncurry kernel
  fun_prop

theorem continuous_velocity : Continuous (uncurry velocity) := by
  unfold uncurry velocity
  fun_prop

theorem hasDerivAt_kernel (a t : ℝ) : HasDerivAt (kernel a) (velocity a t) t := by
  rcases le_total 0 a with ha | ha
  · rw [funext (kernel_of_nonneg ha), velocity_of_nonneg ha]
    simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_cosh (t * Real.sqrt a)).comp t
      ((hasDerivAt_id t).mul_const (Real.sqrt a))
  · rw [funext (kernel_of_nonpos ha), velocity_of_nonpos ha]
    simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_cos (t * Real.sqrt (-a))).comp t
      ((hasDerivAt_id t).mul_const (Real.sqrt (-a)))

theorem hasDerivAt_velocity (a t : ℝ) : HasDerivAt (velocity a) (a * kernel a t) t := by
  rcases le_total 0 a with ha | ha
  · rw [funext (velocity_of_nonneg ha), kernel_of_nonneg ha]
    refine ((Real.hasDerivAt_sinh (t * Real.sqrt a)).comp t
      ((hasDerivAt_id t).mul_const (Real.sqrt a))).const_mul (Real.sqrt a) |>.congr_deriv ?_
    simp only [one_mul]
    calc
      _ = Real.sqrt a ^ 2 * Real.cosh (t * Real.sqrt a) := by ring
      _ = _ := by rw [Real.sq_sqrt ha]
  · rw [funext (velocity_of_nonpos ha), kernel_of_nonpos ha]
    refine (((Real.hasDerivAt_sin (t * Real.sqrt (-a))).comp t
      ((hasDerivAt_id t).mul_const (Real.sqrt (-a)))).const_mul (Real.sqrt (-a))).neg.congr_deriv ?_
    simp only [one_mul]
    calc
      _ = -(Real.sqrt (-a) ^ 2) * Real.cos (t * Real.sqrt (-a)) := by ring
      _ = _ := by rw [Real.sq_sqrt (neg_nonneg.mpr ha), neg_neg]

private theorem cosh_sqrt_le {a b t T : ℝ} (hab : a ≤ b) (ht : |t| ≤ T) :
    Real.cosh (t * Real.sqrt a) ≤ Real.cosh (T * Real.sqrt b) := by
  have hT := (abs_nonneg t).trans ht
  apply Real.cosh_le_cosh.mpr
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg a), abs_of_nonneg (mul_nonneg hT (Real.sqrt_nonneg b))]
  exact mul_le_mul ht (Real.sqrt_le_sqrt hab) (Real.sqrt_nonneg a) hT

theorem abs_kernel_le {a b t T : ℝ} (hab : a ≤ b) (ht : |t| ≤ T) :
    |kernel a t| ≤ Real.cosh (T * Real.sqrt b) := by
  rcases le_total 0 a with ha | ha
  · rw [kernel_of_nonneg ha, abs_of_pos (Real.cosh_pos _)]
    exact cosh_sqrt_le hab ht
  · rw [kernel_of_nonpos ha]
    exact (Real.abs_cos_le_one _).trans (Real.one_le_cosh _)

private theorem abs_sinh_le_cosh (x : ℝ) : |Real.sinh x| ≤ Real.cosh x := by
  rw [Real.abs_sinh, ← Real.cosh_abs x]
  exact (Real.sinh_lt_cosh _).le

private theorem abs_velocity_le {a b t T : ℝ} (hab : a ≤ b) (ht : |t| ≤ T) :
    |velocity a t| ≤ Real.sqrt b * Real.cosh (T * Real.sqrt b) + Real.sqrt (-a) := by
  rcases le_total 0 a with ha | ha
  · rw [velocity_of_nonneg ha, abs_mul, abs_of_nonneg (Real.sqrt_nonneg a)]
    refine le_add_of_le_of_nonneg ?_ (Real.sqrt_nonneg _)
    exact mul_le_mul (Real.sqrt_le_sqrt hab)
      ((abs_sinh_le_cosh _).trans (cosh_sqrt_le hab ht)) (abs_nonneg _) (Real.sqrt_nonneg _)
  · rw [velocity_of_nonpos ha, abs_neg, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      _ ≤ Real.sqrt (-a) * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.sqrt_nonneg _)
      _ ≤ _ := by
        rw [mul_one]
        exact le_add_of_nonneg_left (mul_nonneg (Real.sqrt_nonneg _) (Real.cosh_pos _).le)

/-- The scalar coefficient of the wave equation in the resolvent variable. -/
def coefficient (b : ℝ) (s : ℝ≥0) : ℝ := b - (s : ℝ)⁻¹

/-- The wave displacement multiplied by the square of the resolvent variable. -/
def weightedKernel (b t : ℝ) (s : ℝ≥0) : ℝ := (s : ℝ) ^ 2 * kernel (coefficient b s) t

/-- The time derivative of `weightedKernel`. -/
def weightedVelocity (b t : ℝ) (s : ℝ≥0) : ℝ := (s : ℝ) ^ 2 * velocity (coefficient b s) t

/-- The second time derivative of `weightedKernel`, continuous at the origin. -/
def weightedAcceleration (b t : ℝ) (s : ℝ≥0) : ℝ :=
  (s : ℝ) * (b * (s : ℝ) - 1) * kernel (coefficient b s) t

theorem hasDerivAt_weightedKernel (b t : ℝ) (s : ℝ≥0) :
    HasDerivAt (fun x => weightedKernel b x s) (weightedVelocity b t s) t :=
  (hasDerivAt_kernel (coefficient b s) t).const_mul ((s : ℝ) ^ 2)

theorem hasDerivAt_weightedVelocity (b t : ℝ) (s : ℝ≥0) :
    HasDerivAt (fun x => weightedVelocity b x s) (weightedAcceleration b t s) t := by
  refine ((hasDerivAt_velocity (coefficient b s) t).const_mul ((s : ℝ) ^ 2)).congr_deriv ?_
  by_cases hs : s = 0
  · simp [hs, weightedAcceleration]
  · unfold coefficient weightedAcceleration
    rw [← mul_assoc]
    congr 1
    have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs
    field_simp

theorem abs_weightedKernel_le (b : ℝ) {t T : ℝ} (ht : |t| ≤ T) (s : ℝ≥0) :
    |weightedKernel b t s| ≤ (s : ℝ) ^ 2 * Real.cosh (T * Real.sqrt b) := by
  rw [weightedKernel, abs_mul, abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (abs_kernel_le (sub_le_self _ (by positivity)) ht) (sq_nonneg _)

private theorem abs_weightedVelocity_le (b : ℝ) {t T : ℝ} (ht : |t| ≤ T) (s : ℝ≥0) :
    |weightedVelocity b t s| ≤
      (s : ℝ) ^ 2 * (Real.sqrt b * Real.cosh (T * Real.sqrt b) + |b| + 1) + s := by
  by_cases hs : s = 0
  · simp [hs, weightedVelocity]
  rw [weightedVelocity, abs_mul, abs_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ (s : ℝ) ^ 2 * (Real.sqrt b * Real.cosh (T * Real.sqrt b) +
        Real.sqrt (-coefficient b s)) :=
      mul_le_mul_of_nonneg_left (abs_velocity_le (sub_le_self _ (by positivity)) ht) (sq_nonneg _)
    _ ≤ (s : ℝ) ^ 2 * (Real.sqrt b * Real.cosh (T * Real.sqrt b) + (|b| + 1 + (s : ℝ)⁻¹)) := by
      gcongr
      have h : -coefficient b s ≤ |b| + (s : ℝ)⁻¹ := by
        unfold coefficient
        linarith [neg_le_abs b]
      refine (Real.sqrt_le_sqrt h).trans ?_
      have hx : 0 ≤ |b| + (s : ℝ)⁻¹ := by positivity
      nlinarith [Real.sq_sqrt hx, sq_nonneg (Real.sqrt (|b| + (s : ℝ)⁻¹) - 1 / 2)]
    _ = _ := by
      have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs
      field_simp
      ring

private theorem abs_weightedAcceleration_le (b : ℝ) {t T : ℝ} (ht : |t| ≤ T) (s : ℝ≥0) :
    |weightedAcceleration b t s| ≤ (s : ℝ) * |b * (s : ℝ) - 1| * Real.cosh (T * Real.sqrt b) := by
  rw [weightedAcceleration, abs_mul, abs_mul, abs_of_nonneg s.coe_nonneg]
  exact mul_le_mul_of_nonneg_left (abs_kernel_le (sub_le_self _ (by positivity)) ht)
    (by positivity)

private theorem continuous_resolventProduct {b : ℝ} {w : ℝ≥0 → ℝ} {f : ℝ → ℝ → ℝ}
    (hw : Continuous w) (hf : Continuous (uncurry f)) (hzero : w 0 = 0)
    {g : ℝ × ℝ≥0 → ℝ} (hg : Continuous g) (hg0 : ∀ t, g (t, 0) = 0)
    (hle : ∀ p : ℝ × ℝ≥0, |w p.2 * f (coefficient b p.2) p.1| ≤ g p) :
    Continuous (fun p : ℝ × ℝ≥0 => w p.2 * f (coefficient b p.2) p.1) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t, s⟩
  by_cases hs : s = 0
  · subst s
    have hlim : Tendsto g (𝓝 (t, (0 : ℝ≥0))) (𝓝 0) := by
      simpa only [ContinuousAt, hg0] using hg.continuousAt (x := (t, (0 : ℝ≥0)))
    simpa only [ContinuousAt, hzero, zero_mul] using
      squeeze_zero_norm (fun p => (Real.norm_eq_abs _).trans_le (hle p)) hlim
  · have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs
    have hc : ContinuousAt (fun p : ℝ × ℝ≥0 => (p.2 : ℝ)) (t, s) :=
      (NNReal.continuous_coe.comp continuous_snd).continuousAt
    have hq : ContinuousAt (fun p : ℝ × ℝ≥0 => coefficient b p.2) (t, s) :=
      continuousAt_const.sub (hc.inv₀ hs')
    exact (hw.comp continuous_snd).continuousAt.mul
      (hf.continuousAt.comp (hq.prodMk continuous_fst.continuousAt))

theorem continuous_weightedKernel (b : ℝ) :
    Continuous (fun p : ℝ × ℝ≥0 => weightedKernel b p.1 p.2) := by
  let g (p : ℝ × ℝ≥0) : ℝ := (p.2 : ℝ) ^ 2 * Real.cosh (|p.1| * Real.sqrt b)
  exact continuous_resolventProduct (b := b) (w := fun s => (s : ℝ) ^ 2)
    (by fun_prop) continuous_kernel (by simp)
    (g := g) (by dsimp [g]; fun_prop) (by simp [g])
    (fun p => abs_weightedKernel_le b (t := p.1) le_rfl p.2)

theorem continuous_weightedVelocity (b : ℝ) :
    Continuous (fun p : ℝ × ℝ≥0 => weightedVelocity b p.1 p.2) := by
  let g (p : ℝ × ℝ≥0) : ℝ :=
    (p.2 : ℝ) ^ 2 * (Real.sqrt b * Real.cosh (|p.1| * Real.sqrt b) + |b| + 1) + p.2
  exact continuous_resolventProduct (b := b) (w := fun s => (s : ℝ) ^ 2)
    (by fun_prop) continuous_velocity (by simp)
    (g := g) (by dsimp [g]; fun_prop) (by simp [g])
    (fun p => abs_weightedVelocity_le b (t := p.1) le_rfl p.2)

theorem continuous_weightedAcceleration (b : ℝ) :
    Continuous (fun p : ℝ × ℝ≥0 => weightedAcceleration b p.1 p.2) := by
  let g (p : ℝ × ℝ≥0) : ℝ := (p.2 : ℝ) * |b * (p.2 : ℝ) - 1| * Real.cosh (|p.1| * Real.sqrt b)
  exact continuous_resolventProduct (b := b) (w := fun s => (s : ℝ) * (b * (s : ℝ) - 1))
    (by fun_prop) continuous_kernel (by simp)
    (g := g) (by dsimp [g]; fun_prop) (by simp [g])
    (fun p => abs_weightedAcceleration_le b (t := p.1) le_rfl p.2)

end Langlands.Analysis.ScalarWave

import Langlands.Endoscopy.GenericIntertwining.ArchimedeanPower
import Langlands.LocalFactor.Archimedean.ComplexTateProof
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Abs
import Batteries.Tactic.OpenPrivate

/-! # Real and complex Tate kernels in the open cell -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.RootFourier

open Langlands.LocalFactor MeasureTheory Filter Complex
open scoped Topology ContDiff FourierTransform SchwartzMap

private theorem diff_pow (u : ℂ) : DifferentiableAt ℝ (fun z : ℂ => z ^ u) 1 :=
  (differentiableAt_id.cpow_const (by simp : id (1 : ℂ) ∈ slitPlane)).restrictScalars ℝ

namespace RealRoot

open RealTate

def pairing : Pairing ℝ where
  ψ x y := exp (2 * (Real.pi : ℂ) * I * ((x * y : ℝ) : ℂ))
  symm x y := by rw [mul_comm x y]
  add x t y := by rw [add_mul, ofReal_add, mul_add, exp_add]
  unit x y := norm_exp_two_pi_I_mul _
  cont := by unfold Function.uncurry; fun_prop
  smooth t := (contDiff_const.mul (ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id))).cexp

def kernel (e : Fin 2) (u : ℂ) : ℝ → ℂ := integrand (fun _ => 1) e u

private theorem integrand_eq (f : ℝ → ℂ) (e : Fin 2) (u : ℂ) (x : ℝ) :
    integrand f e u x = f x * kernel e u x := by
  by_cases hx : x = 0 <;> simp [kernel, integrand, hx, mul_assoc]

theorem power (e : Fin 2) (u : ℂ) : PowerKernel (kernel e u) (u.re - 1) where
  measurable := measurable_integrand measurable_const _ _
  one := by simp [kernel, integrand]
  mul x y hx _ := by
    rw [kernel, integrand_mul _ _ _ hx]
    simp only [integrand, hx, ↓reduceIte, one_mul]
  norm x hx := by
    simp [kernel, integrand, hx, norm_pow, norm_real, Real.norm_eq_abs,
      norm_cpow_eq_rpow_re_of_pos (abs_pos.mpr hx)]
  diff := by
    have ha : DifferentiableAt ℝ (fun x : ℝ => |x|) 1 := differentiableAt_id.abs one_ne_zero
    have hd : DifferentiableAt ℝ (fun x : ℝ => ((x / |x| : ℝ) : ℂ)) 1 :=
      ofRealCLM.differentiableAt.comp _ (differentiableAt_id.div ha (by simp))
    have hc : DifferentiableAt ℝ (fun x : ℝ => ((|x| : ℝ) : ℂ) ^ (u - 1)) 1 := by
      have hp : DifferentiableAt ℝ (fun z : ℂ => z ^ (u - 1)) ((|(1 : ℝ)| : ℝ) : ℂ) := by
        simpa using diff_pow (u - 1)
      exact hp.comp 1 (ofRealCLM.differentiableAt.comp _ ha)
    refine ((hd.pow e.val).mul hc).congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds (one_ne_zero : (1 : ℝ) ≠ 0)] with x hx
    simp [kernel, integrand, hx]

/-- The standard gamma quotient in the dual Tate equation. -/
def multiplier (e : Fin 2) (u : ℂ) : ℂ :=
  I ^ e.val * Gammaℝ (u + e.val) / Gammaℝ (1 - u + e.val)

theorem density (e : Fin 2) {u : ℂ} (h₀ : 0 < u.re) (h₁ : u.re < 1) :
    pairing.Represents volume (kernel e u) (fun y => multiplier e u * kernel e (1 - u) y) := by
  have hv : 0 < (1 - u).re := by simp; linarith
  have hw : (1 - u).re < 1 := by simp; linarith
  refine ⟨((power e (1 - u)).localInt volume (by simp; linarith)).smul (multiplier e u), ?_⟩
  intro f hf hs
  let φ : 𝓢(ℝ, ℂ) := hs.toSchwartzMap hf
  have he : (fun x => kernel e u x * pairing.transform volume f x) =
      integrand (𝓕⁻ φ : 𝓢(ℝ, ℂ)) e u := by
    funext x
    rw [integrand_eq, mul_comm, fourierInv_apply_real]
    congr 1
    apply integral_congr_ae
    filter_upwards with z
    exact mul_comm _ _
  rw [he]
  refine ⟨integrable_integrand _ _ h₀, ?_⟩
  have h := zeta_fourierInv_mul_Gammaℝ φ e hv hw
  rw [sub_sub_cancel] at h
  have heq : zeta (𝓕⁻ φ : 𝓢(ℝ, ℂ)) e u = multiplier e u * zeta φ e (1 - u) := by
    rw [multiplier, div_mul_eq_mul_div, eq_div_iff (Gammaℝ_ne_zero_of_re_pos (re_add_pos hv e))]
    exact h
  refine heq.trans ?_
  rw [zeta, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [integrand_eq, mul_left_comm]
  rfl

theorem coefficient (e : Fin 2) {u : ℂ} (h₀ : 0 < u.re) (h₁ : u.re < 1)
    {t y : ℝ} (hy : y ≠ 0) (ht : pairing.ψ t y ≠ 1)
    {f g : ℝ → ℂ} (hf : Continuous f) (hi : Integrable f)
    (hg : ∀ b, g b = ∫ x, kernel e u x * f (b - x)) :
    Integrable (difference t g) ∧ pairing.regularized volume t g y =
      multiplier e u * kernel e (1 - u) y * pairing.transform volume f y := by
  exact (power e u).coefficient volume (by simp; linarith) (by simp; linarith)
    (power e (1 - u)) (density e h₀ h₁) hy ht hf hi hg

end RealRoot

namespace ComplexRoot

open ComplexTate
open private norm_traceChar from Langlands.LocalFactor.Archimedean.ComplexTateIdentity
open private shift gamma_ne_zero re_add_shift_pos zeta_fourier_mul_Gammaℂ from Langlands.LocalFactor.Archimedean.ComplexTateProof

local instance : Measure.IsAddHaarMeasure measure :=
  Measure.IsAddHaarMeasure.smul volume (by simp) (by simp)

def pairing : Pairing ℂ where
  ψ x y := traceChar (x * y)
  symm x y := by rw [mul_comm x y]
  add x t y := by simp only [traceChar, add_mul, add_re, ofReal_add, mul_add, exp_add]
  unit x y := norm_traceChar _
  cont := by unfold Function.uncurry traceChar; fun_prop
  smooth t := (contDiff_const.mul (ofRealCLM.contDiff.comp
    (reCLM.contDiff.comp (contDiff_const.mul contDiff_id)))).cexp

def kernel (m : ℤ) (u : ℂ) : ℂ → ℂ := integrand (fun _ => 1) m u

private theorem integrand_eq (f : ℂ → ℂ) (m : ℤ) (u : ℂ) (x : ℂ) :
    integrand f m u x = f x * kernel m u x := by
  by_cases hx : x = 0 <;> simp [kernel, integrand, hx, mul_assoc]

theorem power (m : ℤ) (u : ℂ) : PowerKernel (kernel m u) (2 * u.re - 2) where
  measurable := measurable_integrand measurable_const _ _
  one := by simp [kernel, integrand, direction]
  mul x y hx hy := by
    simp only [kernel, integrand, hx, hy, mul_ne_zero hx hy, ↓reduceIte, one_mul,
      direction_mul, mul_zpow, norm_mul, ofReal_mul,
      mul_cpow_ofReal_nonneg (norm_nonneg x) (norm_nonneg y)]
    ring
  norm x hx := by simpa [kernel] using norm_integrand hx (fun _ => 1) m u
  diff := by
    have ha : DifferentiableAt ℝ (fun x : ℂ => (‖x‖ : ℂ)) 1 :=
      ofRealCLM.differentiableAt.comp _ (differentiableAt_id.norm ℂ one_ne_zero)
    have hd : DifferentiableAt ℝ direction 1 := by
      unfold direction
      simp only [div_eq_mul_inv]
      exact differentiableAt_id.mul (ha.inv (by simp))
    have hm : DifferentiableAt ℝ (fun z : ℂ => z ^ m) (direction 1) :=
      (differentiableAt_zpow.mpr (Or.inl (direction_ne_zero one_ne_zero))).restrictScalars ℝ
    have hp : DifferentiableAt ℝ (fun z : ℂ => z ^ (2 * u - 2)) (‖(1 : ℂ)‖ : ℂ) := by
      simpa using diff_pow (2 * u - 2)
    refine ((hm.comp 1 hd).mul (hp.comp 1 ha)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds (one_ne_zero : (1 : ℂ) ≠ 0)] with x hx
    simp [kernel, integrand, hx]

/-- The dual Tate quotient for the trace character and twice Lebesgue measure. -/
def multiplier (m : ℤ) (u : ℂ) : ℂ :=
  I ^ m.natAbs * Gammaℂ (u + (m.natAbs : ℂ) / 2) / Gammaℂ (1 - u + (m.natAbs : ℂ) / 2)

theorem density (m : ℤ) {u : ℂ} (h₀ : 0 < u.re) (h₁ : u.re < 1) :
    pairing.Represents measure (kernel m u) (fun y => multiplier m u * kernel (-m) (1 - u) y) := by
  have hv : 0 < (1 - u).re := by simp; linarith
  have hw : (1 - u).re < 1 := by simp; linarith
  have hl := (power (-m) (1 - u)).localInt measure (by rw [finrank_real_complex]; push_cast; linarith)
  refine ⟨hl.smul (multiplier m u), ?_⟩
  intro f hf hs
  let φ : 𝓢(ℂ, ℂ) := hs.toSchwartzMap hf
  have he : (fun x => kernel m u x * pairing.transform measure f x) = integrand (fourier φ) m u := by
    funext x
    rw [integrand_eq, mul_comm, ComplexTate.fourier_apply]
    congr 1
    apply integral_congr_ae
    filter_upwards with z
    exact mul_comm _ _
  rw [he]
  refine ⟨integrable_integrand _ _ h₀, ?_⟩
  have h := zeta_fourier_mul_Gammaℂ φ (-m) hv hw
  simp only [neg_neg, sub_sub_cancel, shift, Int.natAbs_neg] at h
  have heq : zeta (fourier φ) m u = multiplier m u * zeta φ (-m) (1 - u) := by
    have hn := gamma_ne_zero (re_add_shift_pos hv m)
    unfold shift at hn
    rw [multiplier, div_mul_eq_mul_div, eq_div_iff hn]
    exact h
  refine heq.trans ?_
  rw [zeta, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [integrand_eq, mul_left_comm]
  rfl

theorem coefficient (m : ℤ) {u : ℂ} (h₀ : 0 < u.re) (h₁ : u.re < 1 / 2)
    {t y : ℂ} (hy : y ≠ 0) (ht : pairing.ψ t y ≠ 1)
    {f g : ℂ → ℂ} (hf : Continuous f) (hi : Integrable f measure)
    (hg : ∀ b, g b = ∫ x, kernel m u x * f (b - x) ∂measure) :
    Integrable (difference t g) measure ∧ pairing.regularized measure t g y =
      multiplier m u * kernel (-m) (1 - u) y * pairing.transform measure f y := by
  exact (power m u).coefficient measure (by rw [finrank_real_complex]; push_cast; linarith)
    (by rw [finrank_real_complex]; push_cast; linarith) (power (-m) (1 - u))
    (density m h₀ (by linarith)) hy ht hf hi hg

end ComplexRoot
end Langlands.Endoscopy.GenericIntertwining.RootFourier

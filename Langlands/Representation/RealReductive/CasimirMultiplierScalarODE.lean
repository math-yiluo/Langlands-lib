import Langlands.Representation.RealReductive.CasimirMultiplierShift
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The scalar wave equation and the Casimir transform

The solution with initial displacement one and initial velocity zero
is the hyperbolic cosine of a square root of the wave coefficient.
An even time profile averages this solution to the Casimir transform.
-/

noncomputable section

open MeasureTheory Set
open scoped ContDiff

set_option autoImplicit false

namespace Langlands.RealReductive.CasimirMultiplier

/-- The scalar wave with initial displacement one and initial velocity zero. -/
def scalarWave (z : ℂ) (t : ℝ) : ℂ :=
  let s := z ^ (1 / 2 : ℂ)
  (Complex.exp (s * t) + Complex.exp (-s * t)) / 2

private theorem hasDerivAt_cexp_mul_real (s : ℂ) (t : ℝ) :
    HasDerivAt (fun x : ℝ => Complex.exp (s * x)) (s * Complex.exp (s * t)) t := by
  have h : HasDerivAt (fun x : ℂ => s * x) s (t : ℂ) := by
    simpa using (hasDerivAt_id (x := (t : ℂ))).const_mul s
  simpa only [mul_comm] using h.cexp.comp_ofReal

private theorem eqOn_zero_of_hasDerivAt_eq_mul {T : ℝ} (hT : 0 < T) (s : ℂ) {u : ℝ → ℂ}
    (hu : ∀ t ∈ Ioo (-T) T, HasDerivAt u (s * u t) t) (h₀ : u 0 = 0) :
    EqOn u 0 (Ioo (-T) T) := by
  let v (t : ℝ) := u t * Complex.exp (-s * t)
  have hv (t : ℝ) (ht : t ∈ Ioo (-T) T) : HasDerivAt v 0 t := by
    convert (hu t ht).mul (hasDerivAt_cexp_mul_real (-s) t) using 1
    ring
  have hv₀ : v 0 = (0 : ℂ) := by simp [v, h₀]
  have hzero : (0 : ℝ) ∈ Ioo (-T) T := ⟨neg_lt_zero.mpr hT, hT⟩
  have hV : EqOn v 0 (Ioo (-T) T) :=
    isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo _ _).isPreconnected
      (fun t ht => (hv t ht).differentiableAt.differentiableWithinAt) (differentiableOn_const (0 : ℂ))
      (fun t ht => ((hv t ht).deriv).trans (hasDerivAt_const t (0 : ℂ)).deriv.symm) hzero hv₀
  intro t ht
  exact (mul_eq_zero.mp (hV ht)).resolve_right (Complex.exp_ne_zero _)

/-- A solution of the scalar wave equation with zero initial velocity
agrees with `scalarWave` times its initial displacement on the whole
interval. -/
theorem eqOn_mul_scalarWave_of_hasDerivAt {T : ℝ} (hT : 0 < T) (z : ℂ) {F V : ℝ → ℂ}
    (hF : ∀ t ∈ Ioo (-T) T, HasDerivAt F (V t) t)
    (hV : ∀ t ∈ Ioo (-T) T, HasDerivAt V (z * F t) t) (hV₀ : V 0 = 0) :
    EqOn F (fun t => F 0 * scalarWave z t) (Ioo (-T) T) := by
  let s := z ^ (1 / 2 : ℂ)
  let C := fun t : ℝ => (F 0 / 2) * (Complex.exp (s * t) + Complex.exp (-s * t))
  let C₁ := fun t : ℝ => (F 0 / 2) * (s * Complex.exp (s * t) + (-s) * Complex.exp (-s * t))
  have hs : s ^ 2 = z := CasimirMultiplier.sq_cpow_half z
  have hC (t : ℝ) : HasDerivAt C (C₁ t) t :=
    ((hasDerivAt_cexp_mul_real s t).add (hasDerivAt_cexp_mul_real (-s) t)).const_mul _
  have hC₁ (t : ℝ) : HasDerivAt C₁ (z * C t) t := by
    have h := (((hasDerivAt_cexp_mul_real s t).const_mul s).add
      ((hasDerivAt_cexp_mul_real (-s) t).const_mul (-s))).const_mul (F 0 / 2)
    convert h using 1
    dsimp only [C]
    rw [← hs]
    ring
  let d := F - C
  let d₁ := V - C₁
  have hd (t : ℝ) (ht : t ∈ Ioo (-T) T) : HasDerivAt d (d₁ t) t :=
    (hF t ht).sub (hC t)
  have hd₁ (t : ℝ) (ht : t ∈ Ioo (-T) T) : HasDerivAt d₁ (z * d t) t := by
    simpa only [d, Pi.sub_apply, mul_sub] using (hV t ht).sub (hC₁ t)
  have hd₀ : d 0 = 0 := by
    simp only [d, C, Pi.sub_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    ring
  have hd₁₀ : d₁ 0 = 0 := by simp [d₁, C₁, hV₀]
  let w (t : ℝ) := d₁ t - s * d t
  have hw (t : ℝ) (ht : t ∈ Ioo (-T) T) : HasDerivAt w (-s * w t) t := by
    convert (hd₁ t ht).sub ((hd t ht).const_mul s) using 1
    dsimp only [w]
    rw [← hs]
    ring
  have hW := eqOn_zero_of_hasDerivAt_eq_mul hT (-s) hw (by simp [w, hd₁₀, hd₀])
  have hD (t : ℝ) (ht : t ∈ Ioo (-T) T) : HasDerivAt d (s * d t) t :=
    (sub_eq_zero.mp (hW ht)) ▸ hd t ht
  have hzero := eqOn_zero_of_hasDerivAt_eq_mul hT s hD hd₀
  intro t ht
  have he : F t = C t := sub_eq_zero.mp (hzero ht)
  rw [he]
  dsimp only [C, scalarWave, s]
  ring

theorem transform_eq_integral_scalarWave (α : CasimirMultiplier) (z : ℂ) :
    α.transform z = ∫ t : ℝ, α.profile t * scalarWave z t := by
  let s := z ^ (1 / 2 : ℂ)
  have h (u : ℂ) : Integrable (fun t : ℝ => α.profile t * Complex.exp (u * t)) :=
    (α.contDiff_profile.continuous.mul (by fun_prop)).integrable_of_hasCompactSupport
      α.hasCompactSupport_profile.mul_right
  have hneg : (∫ t : ℝ, α.profile t * Complex.exp (-s * t)) =
      ∫ t : ℝ, α.profile t * Complex.exp (s * t) := by
    calc
      (∫ t : ℝ, α.profile t * Complex.exp (-s * t)) =
          ∫ t : ℝ, α.profile (-t) * Complex.exp (-s * ((-t : ℝ) : ℂ)) :=
        (integral_neg_eq_self (fun t : ℝ => α.profile t * Complex.exp (-s * t)) volume).symm
      _ = _ := by simp only [α.profile_neg, Complex.ofReal_neg, neg_mul_neg]
  change (∫ t : ℝ, α.profile t * Complex.exp (s * t)) =
    ∫ t : ℝ, α.profile t * ((Complex.exp (s * t) + Complex.exp (-s * t)) / 2)
  simp_rw [mul_div_assoc', mul_add]
  rw [integral_div, integral_add (h s) (h (-s)), hneg]
  ring

end Langlands.RealReductive.CasimirMultiplier

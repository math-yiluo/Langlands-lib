import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallHeisenbergScalar
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallComplexMoments

/-! # Integration of the translated rows in Heisenberg coordinates -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg

open Langlands.Archimedean.RealBlockFourierFinite Langlands.Archimedean.RealSwapLandingRankOne
open Langlands.NormalizedIntertwining.Archimedean.RealRankOneFourier
open private integrableOn_mode from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealRankOneParity
open ComplexKernel (mixed integral_mixed integrable_mixed)
open _root_.MeasureTheory Set
open scoped Real ComplexConjugate

/-- Reference measure after the central substitution, before the Jacobian. -/
def reference : Measure (ℂ × ℝ) := volume.prod (volume.restrict (Ioo 0 π))

theorem ae_angle : ∀ᵐ x ∂reference, x.2 ∈ Ioo 0 π := by
  rw [reference, Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_Ioo)]
  exact Filter.Eventually.of_forall fun _ => ae_restrict_mem measurableSet_Ioo

/-- The angle factor with the phase measured from the center. -/
def angle (m : ℤ) (s : ℂ) (θ : ℝ) : ℂ :=
  (Real.sin θ : ℂ) ^ s * expMode m (θ - π / 2)

private theorem angle_eq (m : ℤ) (s : ℂ) (θ : ℝ) :
    angle m s θ = expMode m (-(π/2)) * modeIntegrand m (s+1) θ := by
  have h : expMode m (θ - π / 2) = expMode m (-(π/2)) * expMode m θ := by
    rw [expMode, expMode, expMode, ← Complex.exp_add]
    push_cast
    congr 1
    ring
  rw [angle, h, modeIntegrand, add_sub_cancel_right]
  ring

private theorem angle_int (m : ℤ) (s : ℂ) :
    (∫ θ in Ioo 0 π, angle m s θ) = centered m (s+1) := by
  simp_rw [angle_eq]
  rw [integral_const_mul]
  rfl

/-- Density against `reference` without the overall measure constant four. -/
def weight (m : ℤ) (s : ℂ) (x : ℂ × ℝ) : ℂ :=
  ((1 + ‖x.1‖ ^ 2 : ℝ) : ℂ) ^ (-s-1) * angle m s x.2

theorem integrable_weight (m : ℤ) {s : ℂ} (hs : 0 < s.re) :
    Integrable (weight m s) reference := by
  have hp : Integrable (fun z : ℂ => ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ (-s-1)) := by
    simpa [mixed] using (show Integrable (fun z => mixed 0 0 0 0 0 s z) from
      integrable_mixed 0 0 0 0 0 (t := s) (by simp; positivity))
  have ha : IntegrableOn (angle m s) (Ioo 0 π) := by
    rw [funext (angle_eq m s)]
    exact (integrableOn_mode (u := s+1) (by simp; positivity) m).const_mul _
  exact hp.mul_prod ha

/-- Common coefficient of the first translated row. -/
def entry (x : ℂ × ℝ) : ℂ :=
  2 * Real.sin x.2 * expMode 1 (x.2 - π/2) / ((1 + ‖x.1‖ ^ 2 : ℝ) : ℂ)

theorem entry_conj (x : ℂ × ℝ) : conj (entry x) =
    2 * Real.sin x.2 * expMode (-1) (x.2 - π/2) / ((1 + ‖x.1‖ ^ 2 : ℝ) : ℂ) := by
  simp only [entry, expMode, map_div₀, map_mul, map_ofNat, Complex.conj_ofReal,
    ← Complex.exp_conj, Complex.conj_I, Int.cast_neg, Int.cast_one, one_mul, neg_mul, mul_neg]

private theorem step (m k : ℤ) (s : ℂ) {x : ℂ × ℝ} (hx : x.2 ∈ Ioo 0 π) :
    weight m s x * (2 * Real.sin x.2 * expMode k (x.2 - π/2) / ((1 + ‖x.1‖ ^ 2 : ℝ) : ℂ)) =
      2 * weight (m+k) (s+1) x := by
  have hn := Complex.ofReal_ne_zero.mpr (sin_pos_of_mem_Ioo hx).ne'
  have hd : ((1 + ‖x.1‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [weight, weight, angle, angle, show -(s+1)-1 = (-s-1)-1 by ring,
    Complex.cpow_sub (-s-1) 1 hd, Complex.cpow_one, Complex.cpow_add s 1 hn, Complex.cpow_one,
    ← expMode_add, Pi.mul_apply]
  ring

private theorem powers (m : ℤ) (s : ℂ) (p q : ℕ) {x : ℂ × ℝ} (hx : x.2 ∈ Ioo 0 π) :
    weight m s x * entry x ^ p * conj (entry x) ^ q =
      2 ^ (p+q) * weight (m+p-q) (s+p+q) x := by
  induction q with
  | zero =>
    simp only [pow_zero, mul_one, Nat.cast_zero, sub_zero, add_zero]
    induction p with
    | zero => simp
    | succ p ih =>
      rw [pow_succ, ← mul_assoc, ih, mul_assoc, entry, step _ _ _ hx, pow_succ,
        Nat.cast_succ, Nat.cast_succ, ← add_assoc, ← add_assoc, mul_assoc]
  | succ q ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_assoc, entry_conj, step _ _ _ hx, ← Nat.add_assoc,
      pow_succ, Nat.cast_succ, Nat.cast_succ, ← sub_sub, ← add_assoc, sub_eq_add_neg _ 1, mul_assoc]

/-- Integrated translated powers in the two independent degrees. -/
theorem translated {m : ℤ} {e : Fin 2} (he : Even (m + 1 - (e.val : ℤ)))
    (a b : ℂ) (p q : ℕ) {s : ℂ} (hs : 0 < s.re) (hn : s.im ≠ 0) :
    4 * (∫ x, weight m s x * ((entry x * (a + b * x.1)) ^ p *
      (conj (entry x) * (b - a * conj x.1)) ^ q) ∂reference) =
    a ^ p * b ^ q * (constantMode m e s * blend m p 0 s * blend (-m) q 0 s) := by
  have ht : (p : ℝ) + q < 2 * (s+p+q).re := by
    simp only [Complex.add_re, Complex.natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) p, Nat.cast_nonneg (α := ℝ) q]
  have hi : (s+p+q).im ≠ 0 := by simpa using hn
  rw [← shifted_eq he p q hs hn, shifted]
  have h : (∫ x, weight m s x * ((entry x * (a + b * x.1)) ^ p *
      (conj (entry x) * (b - a * conj x.1)) ^ q) ∂reference) =
      ∫ x, (2 : ℂ) ^ (p+q) * (mixed a b 0 p q (s+p+q) x.1 *
        angle (m+p-q) (s+p+q) x.2) ∂reference := by
    apply integral_congr_ae
    filter_upwards [ae_angle] with x hx
    rw [mul_pow, mul_pow]
    have h := powers m s p q hx
    conv_rhs at h => rhs; unfold weight
    rw [mixed]
    linear_combination (a+b*x.1)^p * (b-a*conj x.1)^q * h
  rw [h, integral_const_mul, reference, integral_prod_mul, angle_int, integral_mixed _ _ _ _ ht hi]
  ring

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg

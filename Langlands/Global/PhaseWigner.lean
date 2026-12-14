import Langlands.Global.PhaseAmbiguity

/-! # Covariance of the Wigner transform for phase pairings -/

noncomputable section

set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure
open scoped ComplexConjugate

namespace Langlands.Global.WeilSiegel

variable {X : Type*} [AddCommGroup X] [MeasurableSpace X] (μ : Measure X)
    (b : X → X → Circle) (f : X → ℂ)

/-- The reflected product at doubled position `z`. -/
def reflectedProduct (z x : X) : ℂ := conj (f x) * f (z - x)

/-- The Wigner transform with doubled position and an uncentered character. -/
def phaseWigner (z w : X) : ℂ := phaseFourier μ b (reflectedProduct f z) w

theorem norm_phaseWigner_le (z w : X) :
    ‖phaseWigner μ b f z w‖ ≤ ∫ x, ‖f x‖ * ‖f (z - x)‖ ∂μ := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp [reflectedProduct]

theorem norm_sq_le_integral_phaseWigner (x : X)
    (hinv : (∫ y, phaseWigner μ b f (x + x) y * conj (b x y : ℂ) ∂μ) =
      reflectedProduct f (x + x) x) :
    ‖f x‖ ^ 2 ≤ ∫ y, ‖phaseWigner μ b f (x + x) y‖ ∂μ := by
  have h := norm_integral_le_integral_norm (μ := μ)
    (fun y => phaseWigner μ b f (x + x) y * conj (b x y : ℂ))
  rw [hinv] at h
  simpa [reflectedProduct, sq] using h

/-- A normalized change of variables acts contragrediently on frequencies. -/
theorem phaseWigner_change (U : X →+ X) (V : X → X) (c : ℝ)
    (h : ∀ g : X → ℂ, (c : ℂ) ^ 2 * (∫ x, g (U x) ∂μ) = ∫ x, g x ∂μ)
    (hp : ∀ x y, b (U x) (V y) = b x y) (z w : X) :
    phaseWigner μ b (fun x => c • f (U x)) z w = phaseWigner μ b f (U z) (V w) := by
  unfold phaseWigner phaseFourier
  rw [← h (fun x => reflectedProduct f (U z) x * (b x (V w) : ℂ)), ← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    simp only [reflectedProduct, hp, map_sub, Complex.real_smul, map_mul, Complex.conj_ofReal]
    ring

variable (hb : ∀ x y z, b x (y + z) = b x y * b x z)

include hb in
omit [MeasurableSpace X] in
private theorem pairing_sub (x y z : X) : b x (y - z) = b x y * (b x z)⁻¹ := by
  apply (eq_mul_inv_iff_mul_eq).mpr
  rw [← hb, sub_add_cancel]

include hb in
/-- A quadratic modulation shears the frequency by its polar map. -/
theorem phaseWigner_quadratic (q : X → Circle) (T : X → X)
    (hq : ∀ x z, q (z - x) = q z * q x * (b x (T z))⁻¹) (z w : X) :
    phaseWigner μ b (fun x => f x * (q x : ℂ)) z w =
      (q z : ℂ) * phaseWigner μ b f z (w - T z) := by
  unfold phaseWigner phaseFourier
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    simp only [reflectedProduct, hq, pairing_sub b hb, Circle.coe_mul, map_mul,
      ← Circle.coe_inv_eq_conj, Circle.coe_inv]
    field_simp [Circle.coe_ne_zero]

variable [MeasurableAdd₂ X] [MeasurableNeg X] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] [SFinite μ]

include hb in
/-- Fourier transformation exchanges position and frequency, up to a sign
and a unit phase coming from the uncentered character. -/
theorem phaseWigner_fourier (hs : ∀ x y, b x y = b y x)
    (hm : Measurable fun p : X × X => (b p.1 p.2 : ℂ))
    (hfm : Measurable f) (hf : Integrable f μ)
    (hFm : Measurable (phaseFourier μ b f)) (hF : Integrable (phaseFourier μ b f) μ)
    (hinv : ∀ x, (∫ y, phaseFourier μ b f y * conj (b x y : ℂ) ∂μ) = f x)
    (z w : X) : phaseWigner μ b (phaseFourier μ b f) z w =
      (b w z : ℂ) * phaseWigner μ b f w (-z) := by
  let F := phaseFourier μ b f
  let g := fun x y => conj (F x) * (f y * (b y (z - x) : ℂ)) * (b x w : ℂ)
  have he (x : X) : (∫ y, g x y ∂μ) = reflectedProduct F z x * (b x w : ℂ) := by
    unfold g reflectedProduct
    rw [integral_mul_const, integral_const_mul]
    rfl
  have he' (y : X) : (∫ x, g x y ∂μ) = conj (f (w - y)) * f y * (b y z : ℂ) := by
    rw [← hinv (w - y), ← integral_conj, ← integral_mul_const, ← integral_mul_const]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      simp only [g, F, map_mul, starRingEnd_self_apply, pairing_sub b hb y z x,
        hs (w - y) x, pairing_sub b hb x w y, hs y x, Circle.coe_mul, Circle.coe_inv]
      ring
  have hg : Integrable (Function.uncurry g) (μ.prod μ) := by
    have hm₁ : Measurable fun p : X × X => (b p.2 (z - p.1) : ℂ) :=
      hm.comp (measurable_snd.prodMk (measurable_const.sub measurable_fst))
    have hm₂ : Measurable fun p : X × X => (b p.1 w : ℂ) :=
      hm.comp (measurable_fst.prodMk measurable_const)
    apply (hF.norm.mul_prod hf.norm).mono'
    · exact (((Complex.continuous_conj.measurable.comp (hFm.comp measurable_fst)).mul
        ((hfm.comp measurable_snd).mul hm₁)).mul hm₂).aestronglyMeasurable
    · exact ae_of_all _ fun p => by simp [Function.uncurry, g, F]
  change (∫ x, reflectedProduct F z x * (b x w : ℂ) ∂μ) = _
  simp_rw [← he]
  rw [integral_integral_swap hg]
  simp_rw [he']
  rw [← integral_sub_left_eq_self _ μ w, phaseWigner, phaseFourier, ← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    have hn : b x (-z) = (b x z)⁻¹ := by
      have h0 : b x 0 = 1 := by
        apply mul_left_cancel (a := b x 0)
        rw [← hb, add_zero, mul_one]
      simpa [h0] using pairing_sub b hb x 0 z
    simp only [reflectedProduct, sub_sub_cancel, hs (w - x) z, pairing_sub b hb z,
      hs z w, hs z x, hn, Circle.coe_mul]
    ring

include hb in
/-- The reflected convolution of the Fourier magnitudes bounds the Wigner
transform in the frequency variable. -/
theorem norm_phaseWigner_le_fourier (hs : ∀ x y, b x y = b y x)
    (hm : Measurable fun p : X × X => (b p.1 p.2 : ℂ))
    (hfm : Measurable f) (hf : Integrable f μ)
    (hFm : Measurable (phaseFourier μ b f)) (hF : Integrable (phaseFourier μ b f) μ)
    (hinv : ∀ x, (∫ y, phaseFourier μ b f y * conj (b x y : ℂ) ∂μ) = f x)
    (z w : X) : ‖phaseWigner μ b f z w‖ ≤
      ∫ x, ‖phaseFourier μ b f x‖ * ‖phaseFourier μ b f (-w - x)‖ ∂μ := by
  have h := norm_phaseWigner_le μ b (phaseFourier μ b f) (-w) z
  rwa [phaseWigner_fourier μ b f hb hs hm hfm hf hFm hF, norm_mul, Circle.norm_coe,
    one_mul, neg_neg] at h

end Langlands.Global.WeilSiegel

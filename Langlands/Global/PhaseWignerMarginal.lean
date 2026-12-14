import Langlands.Global.PhaseWigner

/-! # The frequency marginal of the Wigner transform -/

noncomputable section

set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure
open scoped ComplexConjugate

namespace Langlands.Global.WeilSiegel

/-- The squared magnitude of `v` is bounded by the mass of an integrable slice. -/
def HasSquareIntegralBound {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) (v : ℂ)
    (g : Y → ℂ) : Prop :=
  Integrable (fun y => ‖g y‖) μ ∧ ‖v‖ ^ 2 ≤ ∫ y, ‖g y‖ ∂μ

variable {X : Type*} [AddCommGroup X] [MeasurableSpace X] [MeasurableAdd₂ X] [MeasurableNeg X]
    (μ : Measure X) [SFinite μ] [μ.IsAddRightInvariant] (b : X → X → Circle) (f : X → ℂ)
    (hb : ∀ x y z, b x (y + z) = b x y * b x z)
    (hb' : ∀ x y z, b (x + y) z = b x z * b y z)
    (hm : ∀ y, Measurable fun x => (b x y : ℂ)) (hfm : Measurable f) (hf : Integrable f μ)

include hb hb' hm hfm hf

/-- The Fourier transform in doubled position gives the product of Fourier
values at two frequencies. Only the original function needs to be integrable. -/
theorem integral_phaseWigner_mul_pairing (u v : X) :
    Integrable (fun z => ‖phaseWigner μ b f z (-(u + v))‖) μ ∧
    (∫ z, phaseWigner μ b f z (-(u + v)) * (b z v : ℂ) ∂μ) =
      conj (phaseFourier μ b f u) * phaseFourier μ b f v := by
  let g := fun y x => f x * (b x y : ℂ)
  have hgm (y) : Measurable (g y) := hfm.mul (hm y)
  have hg (y) : Integrable (g y) μ := hf.norm.mono' (hgm y).aestronglyMeasurable
    (ae_of_all _ fun x => by simp [g])
  have hc : Integrable (fun x => conj (g u x)) μ := (hg u).norm.mono'
    (Complex.continuous_conj.measurable.comp (hgm u)).aestronglyMeasurable
    (ae_of_all _ fun x => by simp)
  let H := fun z x => conj (g u x) * g v (z - x)
  have hH : Integrable (Function.uncurry H) (μ.prod μ) :=
    (measurePreserving_prod_sub_swap μ μ).integrable_comp_of_integrable (hc.mul_prod (hg v))
  have he (z) : (∫ x, H z x ∂μ) = phaseWigner μ b f z (-(u + v)) * (b z v : ℂ) := by
    rw [phaseWigner, phaseFourier, ← integral_mul_const]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      have hzero : b x 0 = 1 := by
        apply mul_left_cancel (a := b x 0)
        rw [← hb, add_zero, mul_one]
      have hn : b x (-(u + v)) = (b x u * b x v)⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        rw [← hb, ← hb, neg_add_cancel, hzero]
      have hz : b z v = b (z - x) v * b x v := by rw [← hb', sub_add_cancel]
      simp only [H, g, reflectedProduct, map_mul, ← Circle.coe_inv_eq_conj, hn, hz,
        Circle.coe_inv, Circle.coe_mul]
      field_simp [Circle.coe_ne_zero]
  have hnorm (z) : ‖∫ x, H z x ∂μ‖ = ‖phaseWigner μ b f z (-(u + v))‖ := by rw [he]; simp
  simp_rw [← hnorm, ← he]
  refine ⟨hH.integral_prod_left.norm, ?_⟩
  rw [integral_integral_swap hH]
  unfold H
  simp_rw [integral_const_mul, integral_sub_right_eq_self (g v)]
  rw [integral_mul_const, integral_conj]
  rfl

/-- The diagonal frequency marginal bounds the square of a Fourier value. -/
theorem norm_phaseFourier_sq_le_integral_phaseWigner (y : X) :
    HasSquareIntegralBound μ (phaseFourier μ b f y)
      (fun z => phaseWigner μ b f z (-(y + y))) := by
  obtain ⟨hi, he⟩ := integral_phaseWigner_mul_pairing μ b f hb hb' hm hfm hf y y
  refine ⟨hi, ?_⟩
  have h := norm_integral_le_integral_norm (μ := μ)
    (fun z => phaseWigner μ b f z (-(y + y)) * (b z y : ℂ))
  rw [he] at h
  simpa [sq] using h

/-- Transport the diagonal estimate by Fourier covariance. This gives the
position bound from inversion for `f` alone. -/
theorem norm_sq_le_integral_phaseWigner_of_inversion [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
    (hs : ∀ x y, b x y = b y x) (hbm : Measurable fun p : X × X => (b p.1 p.2 : ℂ))
    (hFm : Measurable (phaseFourier μ b f)) (hF : Integrable (phaseFourier μ b f) μ)
    (hinv : ∀ x, (∫ y, phaseFourier μ b f y * conj (b x y : ℂ) ∂μ) = f x)
    (x : X) : HasSquareIntegralBound μ (f x) (phaseWigner μ b f (x + x)) := by
  have h := norm_phaseFourier_sq_le_integral_phaseWigner μ b (phaseFourier μ b f)
    hb hb' hm hFm hF (-x)
  have he : phaseFourier μ b (phaseFourier μ b f) (-x) = f x := by
    refine Eq.trans ?_ (hinv x)
    apply integral_congr_ae
    exact ae_of_all _ fun y => by
      have hn : b y (-x) = (b y x)⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        rw [← hb, neg_add_cancel]
        apply mul_left_cancel (a := b y 0)
        rw [← hb, add_zero, mul_one]
      simp only [hn, hs y x, Circle.coe_inv_eq_conj]
  simp only [HasSquareIntegralBound, he, ← neg_add, neg_neg, phaseWigner_fourier μ b f hb hs hbm hfm hf hFm hF hinv,
    norm_mul, Circle.norm_coe, one_mul] at h
  rw [integral_neg_eq_self (fun y => ‖phaseWigner μ b f (x + x) y‖) μ] at h
  refine ⟨?_, h.2⟩
  simpa only [Function.comp_def, neg_neg] using (measurePreserving_neg μ).integrable_comp_of_integrable h.1

end Langlands.Global.WeilSiegel

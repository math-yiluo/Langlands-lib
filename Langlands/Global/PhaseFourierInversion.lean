import Langlands.Global.QuadraticPhasePoisson

/-! # Fourier inversion at zero from Poisson summation -/

noncomputable section

set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal Pointwise

namespace Langlands.Global.WeilSiegel

variable {X : Type*} [AddCommGroup X] [MeasurableSpace X] (μ : Measure X)
    (b : X → X → Circle) (Γ : AddSubgroup X) [Countable Γ] {s : Set X}
    [MeasurableAdd X] [μ.IsAddLeftInvariant]
    (hb : ∀ x y z, b x (y + z) = b x y * b x z)
    (hb' : ∀ x y z, b (x + y) z = b x z * b y z)
    (hΓ : ∀ γ δ : Γ, b γ δ = 1)
    (hsep : ∀ γ : Γ, γ ≠ 0 → ∃ x, b γ x ≠ 1)

/-- Modulate by a frequency in the ambient group. -/
def phaseModulation (f : X → ℂ) (y x : X) : ℂ := f x * (b x y : ℂ)

omit [MeasurableAdd X] [μ.IsAddLeftInvariant] in
include hb in
theorem phaseFourier_phaseModulation (f : X → ℂ) (y z : X) :
    phaseFourier μ b (phaseModulation b f y) z = phaseFourier μ b f (y + z) := by
  simp only [phaseFourier, phaseModulation, hb, Circle.coe_mul, mul_assoc]

include hb hΓ hsep in
theorem integral_lattice_character (hs : IsAddFundamentalDomain Γ s μ) (γ : Γ) (hγ : γ ≠ 0) :
    (∫ y in s, (b γ y : ℂ) ∂μ) = 0 := by
  obtain ⟨x, hx⟩ := hsep γ hγ
  let f := fun y => (b γ y : ℂ)
  have he : ∀ δ : Γ, ∀ y, f (δ +ᵥ y) = f y := by
    intro δ y
    change (b γ ((δ : X) + y) : ℂ) = _
    rw [hb, hΓ, one_mul]
  have h := hs.setIntegral_eq (hs.vadd_of_comm x) he
  have h' : (∫ y in x +ᵥ s, f y ∂μ) = ∫ y in s, f (x + y) ∂μ :=
    (measurePreserving_add_left μ x).setIntegral_image_emb
      (MeasurableEquiv.addLeft x).measurableEmbedding _ _
  rw [h'] at h
  have hf : ∀ y, f (x + y) = f x * f y := by simp [f, hb]
  simp_rw [hf, integral_const_mul] at h
  by_contra hn
  apply hx
  apply Circle.coe_injective
  exact mul_right_cancel₀ hn (h.symm.trans (one_mul _).symm)

include hb hb' hΓ hsep in
theorem integral_phaseFourier_eq_zero_eval (hs : IsAddFundamentalDomain Γ s μ) (hvol : μ s = 1)
    (hbm : ∀ γ : Γ, Measurable fun y => (b γ y : ℂ)) (f : X → ℂ)
    (hF : Integrable (phaseFourier μ b f) μ) (hf : Summable fun γ : Γ => ‖f γ‖)
    (hp : ∀ y, (∑' γ : Γ, phaseFourier μ b (phaseModulation b f y) γ) =
      ∑' γ : Γ, phaseModulation b f y γ) :
    (∫ x, phaseFourier μ b f x ∂μ) = f 0 := by
  have hμ : IsProbabilityMeasure (μ.restrict s) := ⟨by simp [hvol]⟩
  let F : Γ → X → ℂ := fun γ y => f γ * (b γ y : ℂ)
  have hFi : ∀ γ, Integrable (F γ) (μ.restrict s) := by
    intro γ
    refine Integrable.mono' (integrable_const ‖f γ‖)
      ((measurable_const.mul (hbm γ)).aestronglyMeasurable) ?_
    exact ae_of_all _ fun y => by simp [F]
  have hFs : Summable fun γ => ∫ y in s, ‖F γ y‖ ∂μ := by simpa [F] using hf
  have he (y : X) : (∑' γ : Γ, phaseFourier μ b f (γ + y)) = ∑' γ : Γ, F γ y := by
    rw [← show (∑' γ : Γ, phaseFourier μ b (phaseModulation b f y) γ) = ∑' γ : Γ, F γ y from hp y]
    exact tsum_congr fun γ => by rw [phaseFourier_phaseModulation μ b hb, add_comm]
  rw [← integral_periodization μ Γ hs _ hF]
  simp_rw [he]
  rw [← integral_tsum_of_summable_integral_norm hFi hFs, tsum_eq_single 0]
  · have h0 (y : X) : b 0 y = 1 := by
      have h := hb' 0 0 y
      rw [zero_add] at h
      exact mul_left_cancel (h.symm.trans (mul_one _).symm)
    simp [F, h0]
  · intro γ hγ
    unfold F
    rw [integral_const_mul, integral_lattice_character μ b Γ hb hΓ hsep hs γ hγ, mul_zero]

end Langlands.Global.WeilSiegel

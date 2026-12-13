import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.Analysis.Complex.Circle
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The Fourier transform of a quadratic phase by lattice summation -/

noncomputable section

set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace Langlands.Global.WeilSiegel

variable {X : Type*} [AddCommGroup X] [MeasurableSpace X] (μ : Measure X)
    (b : X → X → Circle) (q : X → Circle)

/-- Fourier integral with the positive sign, expressed through a circle-valued pairing. -/
def phaseFourier (f : X → ℂ) (y : X) : ℂ := ∫ x, f x * (b x y : ℂ) ∂μ

/-- Translate a test after modulation by the same parameter. -/
def phaseTranslate (f : X → ℂ) (y x : X) : ℂ := f (x - y) * (b (x - y) y : ℂ)

variable [MeasurableAdd X] [μ.IsAddLeftInvariant]
    (hb : ∀ x y z, b x (y + z) = b x y * b x z)
    (hb' : ∀ x y z, b (x + y) z = b x z * b y z)

include hb hb' in
theorem phaseFourier_phaseTranslate (f : X → ℂ) (y z : X) :
    phaseFourier μ b (phaseTranslate b f y) z = phaseFourier μ b f (y + z) * (b y z : ℂ) := by
  unfold phaseFourier
  rw [← integral_add_left_eq_self (μ := μ) (fun x => phaseTranslate b f y x * (b x z : ℂ)) y,
    ← integral_mul_const]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    simp only [phaseTranslate, add_sub_cancel_left, hb, hb', Circle.coe_mul]
    ring

variable (Γ : AddSubgroup X) [Countable Γ] {s : Set X}

/-- Unfolding an integrable function as an integral of its periodization. -/
theorem integral_periodization (hs : IsAddFundamentalDomain Γ s μ) (f : X → ℂ)
    (hf : Integrable f μ) :
    (∫ y in s, ∑' γ : Γ, f ((γ : X) + y) ∂μ) = ∫ y, f y ∂μ := by
  rw [hs.integral_eq_tsum'' f hf]
  refine integral_tsum (f := fun γ : Γ => fun y => f ((γ : X) + y)) ?_ ?_
  · intro γ
    exact ((measurePreserving_add_left μ (γ : X)).integrable_comp_of_integrable hf).aestronglyMeasurable.restrict
  · change (∑' γ : Γ, ∫⁻ y in s, ‖f (γ +ᵥ y)‖ₑ ∂μ) ≠ ⊤
    rw [← hs.lintegral_eq_tsum'' (fun y => ‖f y‖ₑ)]
    exact hf.hasFiniteIntegral.ne

variable (hq : ∀ x y, q (x + y) = q x * q y * b x y)
    (hΓ : ∀ γ : Γ, q γ = 1)

omit [Countable Γ] in
include hb hb' hq hΓ in
theorem periodization_quadraticPhase (f : X → ℂ) (y : X)
    (hp : (∑' γ : Γ, phaseFourier μ b (phaseTranslate b f y) γ) =
      ∑' γ : Γ, phaseTranslate b f y γ) :
    (∑' γ : Γ, phaseFourier μ b f (γ + y) * (q (γ + y) : ℂ)) =
      ∑' γ : Γ, f (-(γ + y)) * ((q (-(γ + y)))⁻¹ : Circle) := by
  calc
    _ = ∑' γ : Γ, phaseFourier μ b (phaseTranslate b f y) γ * (q y : ℂ) := by
      refine tsum_congr fun γ => ?_
      rw [add_comm (γ : X), hq, hΓ, mul_one, phaseFourier_phaseTranslate μ b hb hb', Circle.coe_mul]
      ring
    _ = ∑' γ : Γ, phaseTranslate b f y γ * (q y : ℂ) := by
      rw [tsum_mul_right, tsum_mul_right, hp]
    _ = _ := by
      rw [← (Equiv.neg Γ).tsum_eq (fun γ : Γ => f (-(γ + y)) * (((q (-(γ + y)))⁻¹ : Circle) : ℂ))]
      refine tsum_congr fun γ => ?_
      have he : b (γ - y) y * q y = (q (γ - y))⁻¹ := by
        apply eq_inv_of_mul_eq_one_right
        rw [← mul_assoc, mul_right_comm, ← hq, sub_add_cancel, hΓ]
      simp only [Equiv.neg_apply, AddSubgroup.coe_neg, neg_add, neg_neg, ← sub_eq_add_neg,
        phaseTranslate, mul_assoc, ← Circle.coe_mul, he]

omit [AddCommGroup X] [MeasurableAdd X] [μ.IsAddLeftInvariant] in
private theorem integrable_phase {f : X → ℂ} (hf : Integrable f μ) (hqm : Measurable (fun x => (q x : ℂ))) :
    Integrable (fun x => f x * (q x : ℂ)) μ := by
  refine hf.mono (hf.aestronglyMeasurable.mul hqm.aestronglyMeasurable) ?_
  exact Filter.Eventually.of_forall fun x => by simp

include hb hb' hq hΓ in
/-- The global quadratic Fourier identity. Only Poisson summation on the
translated modulations of the given test is required. -/
theorem integral_quadraticPhase_fourier [MeasurableNeg X] [μ.IsNegInvariant]
    (hs : IsAddFundamentalDomain Γ s μ) (hqm : Measurable (fun x => (q x : ℂ))) (f : X → ℂ)
    (hf : Integrable f μ) (hF : Integrable (phaseFourier μ b f) μ)
    (hp : ∀ y, (∑' γ : Γ, phaseFourier μ b (phaseTranslate b f y) γ) =
      ∑' γ : Γ, phaseTranslate b f y γ) :
    (∫ x, phaseFourier μ b f x * (q x : ℂ) ∂μ) = ∫ x, f x * (((q x)⁻¹ : Circle) : ℂ) ∂μ := by
  let g := fun x => f x * (((q x)⁻¹ : Circle) : ℂ)
  have hg : Integrable g μ := integrable_phase μ (fun x => (q x)⁻¹) hf hqm.inv
  have hn : Integrable (fun x => g (-x)) μ := (measurePreserving_neg μ).integrable_comp_of_integrable hg
  rw [← integral_periodization μ Γ hs _ (integrable_phase μ q hF hqm),
    ← integral_neg_eq_self g μ, ← integral_periodization μ Γ hs _ hn]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y =>
    periodization_quadraticPhase μ b q hb hb' Γ hq hΓ f y (hp y))

end Langlands.Global.WeilSiegel

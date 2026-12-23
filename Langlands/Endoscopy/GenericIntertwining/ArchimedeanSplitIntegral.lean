import Langlands.Endoscopy.GenericIntertwining.ArchimedeanTateScalar
import Langlands.Endoscopy.SL2Model
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

/-! # The pinned split integral in archimedean open-cell coordinates -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.RootFourier

open Langlands.LocalFactor Archimedean Complex MeasureTheory Filter SL2

namespace Split

variable {F : Type*} [NontriviallyNormedField F] [NormedAlgebra ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- Normalized induction in upper triangular coordinates, with local absolute value
`‖x‖ ^ m` for real dimension `m`. -/
def UpperLaw (m : ℕ) (χ : Fˣ → ℂˣ) (s : ℂ) (f : G F → ℂ) : Prop :=
  ∀ (x : Fˣ) (y : F) (g : G F), f ((upper x y).val * g) =
    (χ x : ℂ) * (‖(x : F)‖ : ℂ) ^ ((m : ℂ) * (s + 1)) * f g

/-- The pinned intertwining integral. -/
def intertwine (μ : Measure F) (f : G F → ℂ) (g : G F) : ℂ :=
  ∫ x, f (chart x * g) ∂μ

variable (μ : Measure F) [μ.IsAddHaarMeasure] {m : ℕ}

theorem inversion (hn : ∀ x : F, |Algebra.norm ℝ x| = ‖x‖ ^ m) (g : F → ℂ) :
    (Integrable g μ ↔ Integrable (fun x => ((‖x‖ : ℂ) ^ (2 * m))⁻¹ * g x⁻¹) μ) ∧
    (∫ x, g x ∂μ) = ∫ x, ((‖x‖ : ℂ) ^ (2 * m))⁻¹ * g x⁻¹ ∂μ := by
  let D (x : F) := (ContinuousLinearMap.toSpanSingleton F (-(x ^ 2)⁻¹) :
    F →L[F] F).restrictScalars ℝ
  have hd : ∀ x ∈ ({0}ᶜ : Set F), HasFDerivWithinAt (fun z : F => z⁻¹) (D x) {0}ᶜ x :=
    fun x hx => ((hasFDerivAt_inv (show x ≠ 0 from hx)).restrictScalars
      ℝ).hasFDerivWithinAt
  have hdet (x : F) : |(D x).det| = (‖x‖ ^ (2 * m))⁻¹ := by
    change |LinearMap.det (((ContinuousLinearMap.toSpanSingleton F (-(x ^ 2)⁻¹) :
      F →L[F] F) : F →ₗ[F] F).restrictScalars ℝ)| = _
    rw [LinearMap.det_restrictScalars,
      show LinearMap.det ((ContinuousLinearMap.toSpanSingleton F (-(x ^ 2)⁻¹) : F →L[F] F) :
        F →ₗ[F] F) = -(x ^ 2)⁻¹ from ContinuousLinearMap.det_toSpanSingleton _,
      hn, norm_neg, norm_inv, norm_pow, inv_pow, pow_mul]
  have hi : Set.InjOn (fun x : F => x⁻¹) {0}ᶜ := inv_injective.injOn
  have he : (fun x : F => x⁻¹) '' {0}ᶜ = {0}ᶜ := by
    ext x
    simp only [Set.mem_image, Set.mem_compl_singleton_iff]
    exact ⟨by rintro ⟨y, hy, rfl⟩; exact inv_ne_zero hy,
      fun hx => ⟨x⁻¹, inv_ne_zero hx, inv_inv x⟩⟩
  have hs := (measurableSet_singleton (0 : F)).compl
  have hr : μ.restrict {0}ᶜ = μ :=
    Measure.restrict_eq_self_of_ae_mem (compl_mem_ae_iff.mpr (by simp))
  have h₁ := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul μ hs hd hi g
  have h₂ := integral_image_eq_integral_abs_det_fderiv_smul μ hs hd hi g
  simp only [IntegrableOn, he, hr, hdet, Complex.real_smul, ofReal_inv, ofReal_pow] at h₁ h₂
  exact ⟨h₁, h₂⟩

private theorem shift_power {u : ℂ} (hu : u ≠ 0) (m : ℕ) (s : ℂ) :
    (u ^ (2 * m))⁻¹ * u ^ ((m : ℂ) * (s + 1)) = u ^ ((m : ℂ) * (s - 1)) := by
  rw [← cpow_natCast, ← cpow_neg, ← cpow_add _ _ hu]
  push_cast
  ring_nf

theorem convolution (hn : ∀ x : F, |Algebra.norm ℝ x| = ‖x‖ ^ m)
    {χ : Fˣ → ℂˣ} {s : ℂ} {f : G F → ℂ} (hl : UpperLaw m χ s f)
    {K : F → ℂ} (hk : ∀ x : Fˣ, K x = (χ x : ℂ) * (‖(x : F)‖ : ℂ) ^ ((m : ℂ) * (s - 1)))
    (b : F) (hi : Integrable (fun x => K x * f (chart (b - x))) μ) :
    Integrable (fun x => f (chart x * chart b)) μ ∧
    intertwine μ f (chart b) = ∫ x, K x * f (chart (b - x)) ∂μ := by
  have he : (fun x : F => ((‖x‖ : ℂ) ^ (2 * m))⁻¹ * f (chart x⁻¹ * chart b)) =ᵐ[μ]
      fun x => K x * f (chart (b - x)) := by
    filter_upwards [show ∀ᵐ x ∂μ, x ≠ 0 from
      compl_mem_ae_iff.mpr (show μ {(0 : F)} = 0 by simp)] with x hx
    let a := Units.mk0 x hx
    change ((‖(a : F)‖ : ℂ) ^ (2 * m))⁻¹ * f (chart (a : F)⁻¹ * chart b) =
      K a * f (chart (b - (a : F)))
    rw [← Units.val_inv_eq_inv_val, chart_mul_chart, inv_inv, hl, hk, neg_add_eq_sub]
    have h : (‖(a : F)‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr a.ne_zero
    rw [← shift_power h m s]
    ring
  obtain ⟨h₁, h₂⟩ := inversion μ hn (fun x => f (chart x * chart b))
  exact ⟨h₁.mpr (hi.congr he.symm), h₂.trans (integral_congr_ae he)⟩

end Split

open Split

namespace RealRoot

theorem intertwine_chart (d : RealCharacterData) {s : ℂ} (h₀ : 0 < (s + d.exponent).re)
    (h₁ : (s + d.exponent).re < 1) {f : G ℝ → ℂ} (hl : UpperLaw 1 d.character s f)
    (hf : Continuous (f ∘ chart)) (hi : Integrable (f ∘ chart)) (b : ℝ) :
    Integrable (fun x => f (chart x * chart b)) ∧
    intertwine volume f (chart b) = ∫ x, kernel d.parity (s + d.exponent) x * f (chart (b - x)) := by
  refine convolution volume (by intro x; simp [Algebra.norm_self]) hl ?_ b ?_
  · intro x
    simpa only [Real.norm_eq_abs, Nat.cast_one, one_mul] using kernel_character d s x
  · exact (power d.parity (s + d.exponent)).convolution_integrable volume
      (by simpa using h₀) (by linarith) hf hi b

end RealRoot

namespace ComplexRoot

open ComplexTate

local instance : Measure.IsAddHaarMeasure measure :=
  Measure.IsAddHaarMeasure.smul volume (by simp) (by simp)

theorem intertwine_chart (d : ComplexCharacterData) {s : ℂ} (h₀ : 0 < (s + d.exponent).re)
    (h₁ : (s + d.exponent).re < 1) {f : G ℂ → ℂ} (hl : UpperLaw 2 d.character s f)
    (hf : Continuous (f ∘ chart)) (hi : Integrable (f ∘ chart) measure) (b : ℂ) :
    Integrable (fun x => f (chart x * chart b)) measure ∧
    intertwine measure f (chart b) =
      ∫ x, kernel d.weight (s + d.exponent) x * f (chart (b - x)) ∂measure := by
  refine convolution measure (by
    intro x
    rw [Algebra.norm_complex_apply, normSq_eq_norm_sq, abs_of_nonneg (sq_nonneg ‖x‖)])
    hl ?_ b ?_
  · intro x
    simpa only [Nat.cast_ofNat] using kernel_character d s x
  · exact (power d.weight (s + d.exponent)).convolution_integrable measure
      (by rw [finrank_real_complex]; push_cast; linarith) (by linarith) hf hi b

end ComplexRoot
end Langlands.Endoscopy.GenericIntertwining.RootFourier

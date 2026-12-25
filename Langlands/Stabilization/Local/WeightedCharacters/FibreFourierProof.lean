import Langlands.Stabilization.Local.WeightedCharacters.FibreFourier
import Langlands.HarmonicAnalysis.TorusFourierInversion
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! # Inverting the transverse transform at the identity -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Local.WeightedCharacters

open MeasureTheory Langlands.HarmonicAnalysis.TorusFourier Finset
open scoped FourierTransform RealInnerProductSpace

universe u v w x

namespace FibreFourier

variable {Λ : Type v} [Fintype Λ] {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    [SFinite μ] {T : Type w} [MeasurableSpace T] {ν : Measure T} [SFinite ν]
    {Y : Type x} {e : Ω → ℂ} {χ : Y → T → ℂ}

/-- Taking the full coefficient amounts to transforming the partial one. -/
theorem full_eq (hχ : ∀ z, Measurable (χ z) ∧ ∀ t, ‖χ z t‖ = 1)
    (F : Ω × T → ℂ) (hF : Integrable (fun p => Complex.exp (-e p.1) * F p) (μ.prod ν))
    (z : Y) : full μ e ν χ F z = ∫ t, χ z t * partialCoeff μ e F t ∂ν := by
  have hi := hF.bdd_mul (c := 1) (((hχ z).1.comp measurable_snd).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun p => ((hχ z).2 p.2).le)
  simp only [Function.comp_apply] at hi
  rw [full, integral_prod_symm _ hi]
  simp only [integral_const_mul, partialCoeff, contourCoefficient]

private theorem restrict_of_inversion [MeasurableSpace Y] {a : T} {ρ : Measure Y}
    {P : (T → ℂ) → Prop} (c : Λ → ℝ) (transform : (T → ℂ) → Y → ℂ)
    (hχ : ∀ z, Measurable (χ z) ∧ ∀ t, ‖χ z t‖ = 1)
    (ht : ∀ G z, transform G z = ∫ t, χ z t * G t ∂ν)
    (hinv : ∀ G, P G → Integrable G ν → Integrable (transform G) ρ →
      (∫ z, transform G z ∂ρ) = G a) : Restriction c μ e a ν χ ρ P := by
  intro F J hF hJ
  have heq : (fun u => Complex.exp (-e u) * J u) =
      fun u => ∑ l, (c l : ℂ) * (Complex.exp (-e u) * F l (u, a)) := by
    funext u
    rw [hJ, Finset.mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have hi : ∀ l ∈ (univ : Finset Λ),
      Integrable (fun u => (c l : ℂ) * (Complex.exp (-e u) * F l (u, a))) μ := by
    intro l _
    by_cases hl : c l = 0
    · simp [hl]
    · exact (hF l hl).2.1.const_mul _
  unfold contourCoefficient
  rw [heq]
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  refine sum_congr rfl fun l _ => ?_
  rw [integral_const_mul]
  by_cases hl : c l = 0
  · simp [hl]
  obtain ⟨h, _, hc, hz⟩ := hF l hl
  have hf : full μ e ν χ (F l) = transform (partialCoeff μ e (F l)) :=
    funext fun z => (full_eq hχ _ h z).trans (ht _ z).symm
  rw [hf] at hz ⊢
  rw [hinv _ hc h.integral_prod_right hz]
  rfl

end FibreFourier

theorem fibreFourier : FibreFourierStatement := by
  intro Λ _ c Ω _ μ _ e
  constructor
  · intro B _ _ _ _ _
    apply FibreFourier.restrict_of_inversion c WeightedReal.heightCoefficient
    · intro z
      refine ⟨Continuous.measurable (by fun_prop), fun t => ?_⟩
      simp
    · intro G z
      rfl
    · intro G hG hi hti
      have he : WeightedReal.heightCoefficient G = 𝓕 G := by
        funext z
        simp only [WeightedReal.heightCoefficient, Real.fourier_eq, Circle.smul_def, smul_eq_mul]
      rw [he] at hti ⊢
      simpa [Real.fourierInv_eq] using hi.fourierInv_fourier_eq hti hG
  · intro I _ ν _ _
    apply FibreFourier.restrict_of_inversion c (torusFourierCoeff ν)
    · exact fun z => ⟨(continuous_torusCharacter z).measurable, norm_torusCharacter z⟩
    · intro G z
      simp only [torusFourierCoeff, mul_comm]
    · intro G hG _ hti
      have h := hasSum_torusFourierCoeff_mul_conj_of_isProbabilityMeasure ν hG
        (integrable_count_iff.mp hti) 1
      rw [integral_countable hti]
      simpa [measureReal_def, torusCharacter] using h.tsum_eq

end Langlands.Stabilization.Local.WeightedCharacters

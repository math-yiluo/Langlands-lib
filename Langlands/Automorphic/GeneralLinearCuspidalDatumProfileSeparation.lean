import Langlands.Automorphic.GeneralLinearCuspidalDatumWavePacket
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Separation by projected height profiles -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff

set_option autoImplicit false

namespace Langlands.Automorphic.DiscreteHeckeIsolation

private theorem exists_smoothCompactSupport_extension
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (Φ : E →ₗ[ℝ] V) (hΦ : Function.Injective Φ) {h : E → ℂ}
    (hs : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) :
    ∃ h₀ : V → ℂ, ContDiff ℝ ∞ h₀ ∧ HasCompactSupport h₀ ∧ h₀ ∘ Φ = h := by
  obtain ⟨L, hL⟩ := Φ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hΦ)
  let R : V →ₗ[ℝ] V := LinearMap.id - Φ.comp L
  obtain ⟨b, -, hbc, hbs, -, hb⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (x := (0 : V)) (s := univ) Filter.univ_mem
  let h₀ (x : V) : ℂ := h (L x) * (b (R x) : ℂ)
  refine ⟨h₀, ?_, ?_, ?_⟩
  · exact (hs.comp L.toContinuousLinearMap.contDiff).mul
      ((Complex.ofRealCLM.contDiff.comp hbs).comp R.toContinuousLinearMap.contDiff)
  · let join (z : E × V) : V := Φ z.1 + z.2
    have hj : Continuous join :=
      (Φ.toContinuousLinearMap.continuous.comp continuous_fst).add continuous_snd
    refine HasCompactSupport.of_support_subset_isCompact ((hc.isCompact.prod hbc.isCompact).image hj)
      (fun x hx => ?_)
    have hx' : h (L x) * (b (R x) : ℂ) ≠ 0 := hx
    obtain ⟨hh, hb⟩ := mul_ne_zero_iff.mp hx'
    refine ⟨(L x, R x), ⟨subset_tsupport _ hh, subset_tsupport _ (Complex.ofReal_ne_zero.mp hb)⟩, ?_⟩
    change Φ (L x) + (x - Φ (L x)) = x
    abel
  · funext x
    have hLx : L (Φ x) = x := LinearMap.congr_fun hL x
    have hRx : R (Φ x) = 0 := by
      change Φ x - Φ (L (Φ x)) = 0
      rw [hLx, sub_self]
    simp only [Function.comp_apply, h₀, hLx, hRx, hb, Complex.ofReal_one, mul_one]

/-- Every smooth compactly supported profile in Mellin height coordinates is the restriction
of a test profile on the space of block determinant heights. -/
theorem exists_cuspidalDatumMellinProfile {nJ k : ℕ}
    (Φ : EuclideanSpace ℝ (Fin nJ) →ₗ[ℝ] (Fin k → ℝ)) (hΦ : Function.Injective Φ)
    {h : EuclideanSpace ℝ (Fin nJ) → ℂ} (hs : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) :
    ∃ h₀ : (Fin k → ℝ) → ℂ, ContDiff ℝ ∞ h₀ ∧ HasCompactSupport h₀ ∧
      cuspidalDatumMellinProfile Φ h₀ = h :=
  exists_smoothCompactSupport_extension Φ hΦ hs hc

/-- The projected datum profiles detect locally integrable coefficients in the Mellin
height coordinates. -/
def GeneralLinearCuspidalDatumProfileSeparationStatement : Prop :=
  ∀ {nJ k : ℕ} (Φ : EuclideanSpace ℝ (Fin nJ) →ₗ[ℝ] (Fin k → ℝ)),
    Function.Injective Φ →
    ∀ (μ : Measure (EuclideanSpace ℝ (Fin nJ))) [IsLocallyFiniteMeasure μ]
      (f : EuclideanSpace ℝ (Fin nJ) → ℂ), LocallyIntegrable f μ →
      (∀ h₀ : (Fin k → ℝ) → ℂ, ContDiff ℝ ∞ h₀ → HasCompactSupport h₀ →
        (∫ x, starRingEnd ℂ (cuspidalDatumMellinProfile Φ h₀ x) * f x ∂μ) = 0) →
      f =ᵐ[μ] 0

theorem generalLinearCuspidalDatumProfileSeparation :
    GeneralLinearCuspidalDatumProfileSeparationStatement := by
  intro nJ k Φ hΦ μ inst f hf hzero
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hf
  intro b hbs hbc
  obtain ⟨h₀, hs, hc, h⟩ := exists_cuspidalDatumMellinProfile Φ hΦ
    (Complex.ofRealCLM.contDiff.comp hbs) (hbc.comp_left Complex.ofReal_zero)
  simpa only [h, Function.comp_apply, Complex.ofRealCLM_apply, Complex.conj_ofReal,
    Complex.real_smul] using hzero h₀ hs hc

end Langlands.Automorphic.DiscreteHeckeIsolation

import Langlands.Endoscopy.EllipticSL2.Haar
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Haar integrals from averages along the lower unipotent subgroup -/

noncomputable section

open scoped MatrixGroups
open MeasureTheory

namespace Langlands.Endoscopy.EllipticSL2

variable {F : Type} [NormedField F]

/-- Lower unipotent matrix with parameter `s`. -/
def lowerUnipotent (s : F) : SL(2, F) := ⟨!![1, 0; s, 1], by simp [Matrix.det_fin_two]⟩

theorem lowerUnipotent_continuous : Continuous (lowerUnipotent (F := F)) := by
  apply Matrix.SpecialLinearGroup.isClosedEmbedding_val.isEmbedding.continuous_iff.mpr
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

section Average

variable [MeasurableSpace F] [BorelSpace F]
  [MeasurableSpace (SL(2, F))] [BorelSpace (SL(2, F))]
  (μ : Measure (SL(2, F))) [IsFiniteMeasureOnCompacts μ] [μ.IsMulRightInvariant]
  (ds : Measure F) [ds.IsAddHaarMeasure]
  {r : SL(2, F) → F} (hr : Continuous r)
  (he : ∀ x s, r (x * lowerUnipotent s) = r x + s)

include hr he in
theorem lowerUnipotent_average (ψ : F → ℝ) (hψ : Continuous ψ) (hk : HasCompactSupport ψ)
    {H : SL(2, F) → ℂ} (hH : Continuous H) (hc : HasCompactSupport H) :
    (↑(∫ s, ψ s ∂ds) : ℂ) * (∫ x, H x ∂μ) =
      ∫ x, (ψ (-r x) : ℂ) * (∫ s, H (x * lowerUnipotent s) ∂ds) ∂μ := by
  let f := fun (x : SL(2, F)) (s : F) => (ψ (s - r x) : ℂ) * H x
  let g := fun (x : SL(2, F)) (s : F) => (ψ (-r x) : ℂ) * H (x * lowerUnipotent s)
  have hf : Continuous (Function.uncurry f) := by
    change Continuous fun p : SL(2, F) × F => (ψ (p.2 - r p.1) : ℂ) * H p.1
    fun_prop
  have hg : Continuous (Function.uncurry g) := by
    have hn := lowerUnipotent_continuous (F := F)
    change Continuous fun p : SL(2, F) × F => (ψ (-r p.1) : ℂ) * H (p.1 * lowerUnipotent p.2)
    fun_prop
  have hfc : HasCompactSupport (Function.uncurry f) := by
    let e := fun p : SL(2, F) × F => (p.1, p.2 + r p.1)
    apply HasCompactSupport.intro ((hc.isCompact.prod hk.isCompact).image
      (show Continuous e by unfold e; fun_prop))
    rintro ⟨x,s⟩ hx
    change (ψ (s - r x) : ℂ) * H x = 0
    by_cases ha : x ∈ tsupport H
    · have hb : s - r x ∉ tsupport ψ := fun hb => hx ⟨(x,s - r x), ⟨ha,hb⟩, by simp [e]⟩
      simp [image_eq_zero_of_notMem_tsupport hb]
    · simp [image_eq_zero_of_notMem_tsupport ha]
  have rel (x : SL(2, F)) (s : F) : f (x * lowerUnipotent s) s = g x s := by
    simp only [f, g, he, show s - (r x + s) = -r x by abel]
  have hgc : HasCompactSupport (Function.uncurry g) := by
    let e := fun p : SL(2, F) × F => (p.1 * (lowerUnipotent p.2)⁻¹, p.2)
    have hn := lowerUnipotent_continuous (F := F)
    apply HasCompactSupport.intro (hfc.isCompact.image (show Continuous e by unfold e; fun_prop))
    rintro ⟨x,s⟩ hx
    change g x s = 0
    rw [← rel]
    have hn' : (x * lowerUnipotent s,s) ∉ tsupport (Function.uncurry f) :=
      fun h => hx ⟨_,h,by simp [e]⟩
    exact image_eq_zero_of_notMem_tsupport (f := Function.uncurry f) hn'
  calc
    _ = ∫ x, (∫ s, f x s ∂ds) ∂μ := by
      rw [← integral_const_mul]
      congr 1
      funext x
      simp only [f, integral_mul_const, integral_complex_ofReal, integral_sub_right_eq_self]
    _ = ∫ s, (∫ x, f x s ∂μ) ∂ds := integral_integral_swap_of_hasCompactSupport hf hfc
    _ = ∫ s, (∫ x, g x s ∂μ) ∂ds := by
      congr 1
      funext s
      simpa only [rel] using (integral_mul_right_eq_self (μ := μ) (fun x => f x s)
        (lowerUnipotent s)).symm
    _ = ∫ x, (∫ s, g x s ∂ds) ∂μ := (integral_integral_swap_of_hasCompactSupport hg hgc).symm
    _ = _ := by simp only [g, integral_const_mul]

include hr he in
theorem integral_eq_of_lowerUnipotent_average_eq [ProperSpace F]
    {H J : SL(2, F) → ℂ} (hH : Continuous H) (hc : HasCompactSupport H)
    (hJ : Continuous J) (hd : HasCompactSupport J)
    (h : ∀ x : SL(2, F), (∫ s, H (x * lowerUnipotent s) ∂ds) =
      ∫ s, J (x * lowerUnipotent s) ∂ds) : (∫ x, H x ∂μ) = ∫ x, J x ∂μ := by
  obtain ⟨ψ, hk, hp, hn⟩ := exists_continuous_nonneg_pos (0 : F)
  have hpos : 0 < ∫ s, ψ s ∂ds :=
    ψ.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hk hp hn
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne')
  rw [lowerUnipotent_average μ ds hr he ψ ψ.continuous hk hH hc,
    lowerUnipotent_average μ ds hr he ψ ψ.continuous hk hJ hd]
  simp only [h]

end Average

end Langlands.Endoscopy.EllipticSL2

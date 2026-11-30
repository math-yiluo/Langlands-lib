import Langlands.Global.Factors.RealTwoBlockJacquetContinuation

/-! # The two-block Jacquet integral as a continued Borel Jacquet functional -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped Matrix.Norms.Operator Topology

namespace Langlands.Global.CuspidalPairEisenstein.LocalJacquet.RealTwoBlock

open MeasureTheory
open Langlands.Archimedean Langlands.GeneralLinear Langlands.LocalFactor.Archimedean
open Langlands.Global.RankinSelbergGlobal
open RealGodement RealGodementProfiles RealIwasawa OpenCell

variable {r t : ℕ}

local notation "UN" => Matrix.unitaryGroup (Fin (r + t + 2)) ℝ

/-! ## Chambers of concatenated exponents -/

theorem blockCat_mem_realSpectralChamber {f : Fin (r + 1) → ℂ} {g : Fin (t + 1) → ℂ}
    (hf : f ∈ realSpectralChamber r) (hg : g ∈ realSpectralChamber t)
    (hfg : (g 0).re < (f (Fin.last r)).re) : blockCat f g ∈ realSpectralChamber (r + t + 1) := by
  intro k
  unfold blockCat
  simp only [Fin.val_succ, Fin.val_castSucc]
  by_cases h1 : (k : ℕ) + 1 < r + 1
  · have h2 : (k : ℕ) < r + 1 := by omega
    simp only [h1, h2, ↓reduceDIte]
    have h := hf ⟨k, by omega⟩
    convert h using 3 <;> exact Fin.ext (by simp)
  · by_cases h2 : (k : ℕ) < r + 1
    · simp only [h1, h2, ↓reduceDIte]
      have e1 : (⟨(k : ℕ) + 1 - (r + 1), by omega⟩ : Fin (t + 1)) = 0 := Fin.ext (by simp; omega)
      have e2 : (⟨(k : ℕ), h2⟩ : Fin (r + 1)) = Fin.last r := Fin.ext (by simp; omega)
      rw [e1, e2]
      exact hfg
    · simp only [h1, h2, ↓reduceDIte]
      have h := hg ⟨(k : ℕ) - (r + 1), by omega⟩
      convert h using 3 <;> first | rfl | exact Fin.ext (by simp; omega)

theorem re_shift₁_nonneg {s : ℂ} (hs : 0 ≤ s.re) : 0 ≤ (shift₁ r t s).re := by
  unfold shift₁
  rw [Complex.div_natCast_re]
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero]
  positivity

theorem re_shift₂_nonneg {s : ℂ} (hs : 0 ≤ s.re) : 0 ≤ (shift₂ r t s).re := by
  unfold shift₂
  rw [Complex.div_natCast_re]
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero]
  positivity

theorem differentiable_blockCat {F₁ : ℂ → Fin (r + 1) → ℂ} {F₂ : ℂ → Fin (t + 1) → ℂ}
    (h₁ : Differentiable ℂ F₁) (h₂ : Differentiable ℂ F₂) :
    Differentiable ℂ fun w => blockCat (F₁ w) (F₂ w) := by
  refine differentiable_pi.mpr fun k => ?_
  unfold blockCat
  split_ifs with hk
  · exact differentiable_pi.mp h₁ _
  · exact differentiable_pi.mp h₂ _

theorem differentiable_twistedExponents {F₁ : ℂ → Fin (r + 1) → ℂ} {F₂ : ℂ → Fin (t + 1) → ℂ}
    (h₁ : Differentiable ℂ F₁) (h₂ : Differentiable ℂ F₂) (s : ℂ) :
    Differentiable ℂ fun w => twistedExponents (F₁ w) (F₂ w) s := by
  unfold twistedExponents
  refine differentiable_blockCat ?_ ?_
  · exact differentiable_pi.mpr fun i => (differentiable_pi.mp h₁ i).add_const _
  · exact differentiable_pi.mpr fun j => (differentiable_pi.mp h₂ j).add_const _

variable {p₁ : Fin (r + 1) → Fin 2} {p₂ : Fin (t + 1) → Fin 2}

/-- **The two-block Jacquet integral is a continued Borel functional.** For every orthogonal compact
profile of parity `blockCat p₁ p₂` and all block exponents there is a half-plane of twists on which
the Jacquet integral of the two-block section converges absolutely and equals the continued Borel
Jacquet functional at the identity at the twisted concatenated exponents. -/
theorem exists_integral_eq_canonicalJacquetFamily (a : ℝˣ) {φ : UN → ℂ}
    (hφ : IsCompactProfile (blockCat p₁ p₂) φ) (z₁ : Fin (r + 1) → ℂ) (z₂ : Fin (t + 1) → ℂ) :
    ∃ σ : ℝ, ∀ s : ℂ, σ < s.re →
      Integrable (fun X : Fin (t + 1) × Fin (r + 1) → ℝ =>
        jacquetIntegrand ℝ r t (fun x => (realScaledCharacter (-a)).complex x)
          (twoBlockSection a p₁ p₂ z₁ z₂ φ) s (Matrix.of fun i j => X (i, j))) (rectMeasure r t a) ∧
      ∫ X, jacquetIntegrand ℝ r t (fun x => (realScaledCharacter (-a)).complex x)
          (twoBlockSection a p₁ p₂ z₁ z₂ φ) s (Matrix.of fun i j => X (i, j)) ∂(rectMeasure r t a) =
        canonicalJacquetFamily a hφ (twistedExponents z₁ z₂ s) 1 := by
  set D₁ : Fin (r + 1) → ℂ := fun i => -((i : ℕ) : ℂ) with hD₁
  set D₂ : Fin (t + 1) → ℂ := fun j => -((r + 1 + (j : ℕ) : ℕ) : ℂ) with hD₂
  set A : ℝ := ∑ i, |(z₁ i).re| + ∑ j, |(z₂ j).re| with hAdef
  have hA₁ : ∀ i, |(z₁ i).re| ≤ A := fun i => by
    have h1 := Finset.single_le_sum (f := fun i => |(z₁ i).re|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)
    have h2 : 0 ≤ ∑ j, |(z₂ j).re| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hA₂ : ∀ j, |(z₂ j).re| ≤ A := fun j => by
    have h1 := Finset.single_le_sum (f := fun j => |(z₂ j).re|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)
    have h2 : 0 ≤ ∑ i, |(z₁ i).re| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hA : 0 ≤ A := le_trans (abs_nonneg _) (hA₁ 0)
  obtain ⟨σ, hσ, hcont⟩ := exists_jacquetIntegral_holomorphic a (-a) hφ z₁ D₁ z₂ D₂ (2 * A + 2)
  refine ⟨σ, fun s hs => ?_⟩
  obtain ⟨hint, hdiff⟩ := hcont s hs
  have hs0 : 0 ≤ s.re := by linarith
  -- chamber conditions along the line
  have hζ₁ : ∀ w : ℂ, 2 * A < w.re → (fun i => z₁ i + w * D₁ i) ∈ realSpectralChamber r := by
    intro w hw i
    simp only [hD₁, Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
      Complex.natCast_re, Complex.natCast_im, neg_zero, mul_zero, sub_zero, Fin.val_succ,
      Fin.val_castSucc]
    push_cast
    have := hA₁ i.succ
    have := hA₁ i.castSucc
    have := le_abs_self (z₁ i.succ).re
    have := neg_abs_le (z₁ i.castSucc).re
    nlinarith
  have hζ₂ : ∀ w : ℂ, 2 * A < w.re → (fun j => z₂ j + w * D₂ j) ∈ realSpectralChamber t := by
    intro w hw j
    simp only [hD₂, Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
      Complex.natCast_re, Complex.natCast_im, neg_zero, mul_zero, sub_zero, Fin.val_succ,
      Fin.val_castSucc]
    push_cast
    have := hA₂ j.succ
    have := hA₂ j.castSucc
    have := le_abs_self (z₂ j.succ).re
    have := neg_abs_le (z₂ j.castSucc).re
    nlinarith
  have hZ : ∀ w : ℂ, 2 * A < w.re →
      twistedExponents (fun i => z₁ i + w * D₁ i) (fun j => z₂ j + w * D₂ j) s ∈
        realSpectralChamber (r + t + 1) := by
    intro w hw
    unfold twistedExponents
    refine blockCat_mem_realSpectralChamber (mem_realSpectralChamber_add_const (hζ₁ w hw) _)
      (mem_realSpectralChamber_add_const (hζ₂ w hw) _) ?_
    have h1 := re_shift₁_nonneg (r := r) (t := t) hs0
    have h2 := re_shift₂_nonneg (r := r) (t := t) hs0
    simp only [hD₁, hD₂, Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
      Complex.natCast_re, Complex.natCast_im, neg_zero, mul_zero, sub_zero, Fin.val_last,
      Fin.val_zero]
    push_cast
    have := hA₂ 0
    have := hA₁ (Fin.last r)
    have := le_abs_self (z₂ 0).re
    have := neg_abs_le (z₁ (Fin.last r)).re
    nlinarith
  -- the identity theorem along the line
  have hJ : Differentiable ℂ fun w : ℂ => canonicalJacquetFamily a hφ
      (twistedExponents (fun i => z₁ i + w * D₁ i) (fun j => z₂ j + w * D₂ j) s) 1 :=
    ((canonicalJacquetFamily_properties a hφ).2.2.1 [] 1).comp
      (differentiable_twistedExponents (differentiable_linePath z₁ D₁) (differentiable_linePath z₂ D₂) s)
  have hz₀ : ((2 * A + 1 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) (2 * A + 2) := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  have hEq := (hdiff.analyticOnNhd Metric.isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
    (hJ.differentiableOn.analyticOnNhd Metric.isOpen_ball) (convex_ball (0 : ℂ) _).isPreconnected hz₀
    (by
      have hopen : IsOpen {w : ℂ | 2 * A < w.re} := isOpen_lt continuous_const Complex.continuous_re
      filter_upwards [hopen.mem_nhds (show 2 * A < ((2 * A + 1 : ℝ) : ℂ).re by
        rw [Complex.ofReal_re]; linarith)] with w hw
      exact (canonicalJacquetFamily_twisted_eq_integral a (hζ₁ w hw) (hζ₂ w hw) s (hZ w hw) hφ).symm)
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (2 * A + 2) := Metric.mem_ball_self (by linarith)
  have hline₁ : (fun i => z₁ i + (0 : ℂ) * D₁ i) = z₁ := by funext i; simp
  have hline₂ : (fun j => z₂ j + (0 : ℂ) * D₂ j) = z₂ := by funext j; simp
  have hI := hint 0 h0
  have hE := hEq h0
  simp only [hline₁, hline₂] at hI hE
  exact ⟨hI, hE⟩

end Langlands.Global.CuspidalPairEisenstein.LocalJacquet.RealTwoBlock

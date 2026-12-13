import Langlands.Analysis.Complex.RightQuotientGrowth
import Langlands.Global.GeneralLinearResidualBlockSwapBoundedContour

/-! # A contour shift under a quotient bound -/

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Topology
set_option autoImplicit false

namespace Langlands.Global.CuspidalPairEisenstein

open Langlands.Analysis Langlands.ComplexAnalysis
open Langlands.LocalFactor.Archimedean (HasStripExponentialGrowth)
/-- A meromorphic continuation from a right half-plane with a common
entire denominator satisfying the strip growth conditions. -/
def HasRightQuotientContinuation (f : ℂ → ℂ) : Prop :=
  ∃ (s : ℝ) (H : ℂ → ℂ), Meromorphic H ∧ (∀ z : ℂ, s < z.re → H z = f z) ∧
    HasRightQuotientGrowth H

variable {f M : ℂ → ℂ} {cond : Prop} {σ : ℝ}

/-- The denominator found for one continuation also works for the one
with the prescribed boundary values. -/
theorem IsBoundedContourContinuation.quotient_growth
    (h : IsBoundedContourContinuation f M cond σ) (hg : HasRightQuotientContinuation f) :
    HasRightQuotientGrowth M := by
  obtain ⟨_, hM, _, heM, _⟩ := h
  obtain ⟨s, H, hH, heH, G, F, hG, hn, hGg, hF, he⟩ := hg
  have heq := FunctionalEquationComparison.eq_on_halfplane_meromorphicEq (σ := max σ s) hM hH
    (fun z hz => (heM z ((le_max_left _ _).trans_lt hz)).trans
      (heH z ((le_max_right _ _).trans_lt hz)).symm)
  refine ⟨G, F, hG, hn, hGg, hF, EventuallyEq.trans ?_ he⟩
  exact EventuallyEq.mul (EventuallyEq.refl _ _)
    (eventuallyEq_codiscrete_iff_forall_eventuallyEq_nhdsNE.mpr heq)

/-- Analytic normal form after removing the possible pole has at most
linear growth between the two edges. -/
theorem IsBoundedContourContinuation.numerator_growth_of_quotient
    (h : IsBoundedContourContinuation f M cond σ) {a : ℝ} (ha : σ < a)
    (hg : HasRightQuotientContinuation f) :
    HasPolynomialGrowthOnVerticalStrip 0 a (rightHalfPlanePoleNumerator M) := by
  have hq := h.quotient_growth hg
  obtain ⟨hσ, hM, hp, _, ⟨B, hb⟩, hr⟩ := h
  obtain ⟨D, hD⟩ := hr a ha
  have hm : Meromorphic (fun u : ℂ => u - 1) := fun _ =>
    (analyticAt_id.sub analyticAt_const).meromorphicAt
  obtain ⟨L, hL, hle⟩ := hq.linear_bound (N := rightHalfPlanePoleNumerator M)
    (fun _ hz => hp.analyticAt_numerator hM hz)
    (fun z _ => (hm.fun_mul hM).meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ z))
    (zero_lt_one.trans (hσ.trans_lt ha)) (B := B) (fun z hz => (hb z hz).2) hD
  exact ⟨L, 1, hL, fun z hz => by simpa only [pow_one] using hle z hz⟩

local notation "V[" n "]" => EuclideanSpace ℝ (Fin n)

/-- Shift the original contour using a common denominator for the continuation. -/
theorem IsBoundedContourContinuation.verticalLineIntegral_shift_of_quotient
    (h : IsBoundedContourContinuation f M cond σ) {a : ℝ} (ha : σ < a)
    (hg : HasRightQuotientContinuation f)
    {n : ℕ} {source : V[1] → ℂ} {target : V[n] → ℂ}
    (hs : ContDiff ℝ (⊤ : ℕ∞) source) (hss : HasCompactSupport source)
    (ht : ContDiff ℝ (⊤ : ℕ∞) target) (hts : HasCompactSupport target) (d : Fin n → ℝ) :
    let W := blockSwapContourWeight source target (fun j => (d j : ℂ))
    I * verticalLineIntegral (W * f) a - I * verticalLineIntegral (W * M) 0 =
      (2 * Real.pi : ℂ) * I * (W 1 * rightHalfPlanePoleNumerator M 1) := by
  intro W
  have hpoly := h.numerator_growth_of_quotient ha hg
  obtain ⟨hσ, hM, hp, he, _, _⟩ := h
  have h₁ := hσ.trans_lt ha
  have hright : verticalLineIntegral (W * f) a = verticalLineIntegral (W * M) a := by
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    exact congrArg (W (((a : ℂ) + (y : ℂ) * I)) * ·) (he (((a : ℂ) + (y : ℂ) * I)) (by simpa using ha)).symm
  rw [hright, ← verticalLineIntegral_mul_toMeromorphicNFOn hM W a,
    ← verticalLineIntegral_mul_toMeromorphicNFOn hM W 0]
  exact hp.verticalLineIntegral_shift_of_polynomialGrowth hM le_rfl zero_lt_one h₁ hpoly
    hs hss ht hts d

end Langlands.Global.CuspidalPairEisenstein

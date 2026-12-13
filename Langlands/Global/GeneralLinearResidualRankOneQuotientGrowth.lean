import Langlands.Analysis.Complex.RightQuotientGrowth
import Langlands.Global.GeneralLinearResidualRankOneSign
import Langlands.Global.Factors.CuspidalPairPoleProfileMeromorphy

/-! # A common denominator from the completed rank-one scalar -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

open Complex Filter Set
open scoped Topology

namespace Langlands.ComplexAnalysis

open LocalFactor.Archimedean (HasStripExponentialGrowth)

theorem HasRightStripExponentialGrowth.mul {f g : ℂ → ℂ}
    (hf : HasRightStripExponentialGrowth f) (hg : HasRightStripExponentialGrowth g) :
    HasRightStripExponentialGrowth (f * g) := by
  intro b
  obtain ⟨C, K, T, hC, hK, hf⟩ := hf b
  obtain ⟨D, L, U, hD, hL, hg⟩ := hg b
  refine ⟨C * D, K + L, max T U, by positivity, by positivity, fun s ha hb hs => ?_⟩
  rw [Pi.mul_apply, norm_mul, add_mul, Real.exp_add, mul_mul_mul_comm C]
  exact mul_le_mul (hf s ha hb ((le_max_left _ _).trans hs))
    (hg s ha hb ((le_max_right _ _).trans hs)) (norm_nonneg _) (by positivity)

end Langlands.ComplexAnalysis

namespace Langlands.Global.GeneralLinearResidual

open Langlands.ComplexAnalysis CuspidalPairPoles
open Langlands.LocalFactor.Archimedean (HasStripExponentialGrowth)

/-- The factor clearing the shifted pair L-function's possible poles at
`-1` and `0` is included in the denominator. -/
def rankOneEntireDenominator (Λ E : ℂ → ℂ) (z : ℂ) :=
  regularizeSimplePoles Λ (z + 1) * E z

private theorem growth_id : HasStripExponentialGrowth (fun z : ℂ => z) := by
  intro a b
  let X := max |a| |b|
  have hX : 0 ≤ X := (abs_nonneg _).trans (le_max_left _ _)
  refine ⟨X + 1, 1, 0, by positivity, by norm_num, fun z ha hb _ => ?_⟩
  have hz : |z.re| ≤ X := abs_le.mpr
    ⟨by dsimp [X]; linarith [neg_abs_le a, le_max_left |a| |b|],
     by dsimp [X]; linarith [le_abs_self b, le_max_right |a| |b|]⟩
  rw [one_mul]
  refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
  nlinarith [Real.add_one_le_exp |z.im|, mul_nonneg hX (abs_nonneg z.im),
    mul_le_mul_of_nonneg_left (Real.add_one_le_exp |z.im|) hX]

private theorem growth_pair {Λ : ℂ → ℂ} (hb : IsBoundedInVerticalStrips Λ) :
    HasStripExponentialGrowth Λ := by
  intro a b
  obtain ⟨C, hC⟩ := hb a b 1 zero_lt_one
  refine ⟨max C 0, 0, 1, le_max_right _ _, le_rfl, fun z ha hz ht => ?_⟩
  rw [zero_mul, Real.exp_zero, mul_one]
  exact (hC z ha hz (ht.trans (Complex.abs_im_le_norm z))
    (ht.trans (by simpa using Complex.abs_im_le_norm (z - 1)))).trans (le_max_left _ _)

private theorem growth_shift {Λ : ℂ → ℂ} (h : HasStripExponentialGrowth Λ) :
    HasStripExponentialGrowth (fun z => Λ (z + 1)) := by
  intro a b
  obtain ⟨C, K, T, hC, hK, ht⟩ := h (a + 1) (b + 1)
  refine ⟨C, K, T, hC, hK, fun z ha hb hz => ?_⟩
  simpa using ht (z + 1) (by simpa using ha) (by simpa using hb) (by simpa using hz)

variable {Λ E M N : ℂ → ℂ} {cond : Prop}

private theorem shifted_off {z : ℂ} (hz : z ≠ 0) (hn : z ≠ -1) :
    z + 1 ∉ ({0, 1} : Set ℂ) := by
  simp [add_eq_zero_iff_eq_neg, hz, hn]

/-- A strip-bounded completed pair gives a denominator of exponential growth. -/
theorem rankOneEntireDenominator_spec (hp : HasSimplePoleProfile Λ cond)
    (hb : IsBoundedInVerticalStrips Λ) (h₂ : Λ 2 ≠ 0)
    (he : ∀ s : ℂ, AnalyticAt ℂ E s ∧ E s ≠ 0) (hg : HasStripExponentialGrowth E) :
    Differentiable ℂ (rankOneEntireDenominator Λ E) ∧ rankOneEntireDenominator Λ E 1 ≠ 0 ∧
      HasStripExponentialGrowth (rankOneEntireDenominator Λ E) := by
  obtain ⟨ha, hoff, _⟩ := regularizeSimplePoles_spec hp.1 fun p h =>
    ⟨(hp.2 p h).1, (hp.2 p h).2.1⟩
  refine ⟨fun z => ?_, ?_, ?_⟩
  · have hs : AnalyticAt ℂ (fun u : ℂ => u + 1) z := analyticAt_id.add analyticAt_const
    have ht : AnalyticAt ℂ (fun u => regularizeSimplePoles Λ (u + 1)) z :=
      (ha (z + 1) (mem_univ _)).comp (f := fun u => u + 1) hs
    exact (ht.mul (he z).1).differentiableAt
  · rw [rankOneEntireDenominator, show (1 : ℂ) + 1 = 2 by norm_num, hoff 2 (by norm_num)]
    exact mul_ne_zero (mul_ne_zero (by norm_num) h₂) (he 1).2
  · have h₁ := growth_id.add (HasStripExponentialGrowth.const 1)
    have ht := ((h₁.mul growth_id).mul (growth_shift (growth_pair hb))).mul hg
    intro a b
    obtain ⟨C, K, T, hC, hK, ht⟩ := ht a b
    refine ⟨C, K, max T 1, hC, hK, fun z ha hb hz => ?_⟩
    have hzi := (le_max_right _ _).trans hz
    have hz₀ : z ≠ 0 := by intro h; norm_num [h] at hzi
    have hzn : z ≠ -1 := by intro h; norm_num [h] at hzi
    rw [rankOneEntireDenominator, hoff _ (shifted_off hz₀ hzn), add_sub_cancel_right]
    exact ht z ha hb ((le_max_left _ _).trans hz)

/-- Cancellation is performed only in punctured germs, so choices of values
at the exceptional points of the meromorphic factors do not affect it. -/
theorem rankOneEntireDenominator_mul (hp : HasSimplePoleProfile Λ cond) (h₂ : Λ 2 ≠ 0)
    (he : ∀ s : ℂ, AnalyticAt ℂ E s ∧ E s ≠ 0)
    (hn : (fun z => M z / rankOneNormalizingScalar Λ E z) =ᶠ[codiscrete ℂ] N) :
    rankOneEntireDenominator Λ E * M =ᶠ[codiscrete ℂ] fun z => (z + 1) * z * Λ z * N z := by
  obtain ⟨_, hoff, _⟩ := regularizeSimplePoles_spec hp.1 fun p h =>
    ⟨(hp.2 p h).1, (hp.2 p h).2.1⟩
  have hm := hp.meromorphic
  have ha := hp.1.analyticAt (show ({0, 1} : Set ℂ)ᶜ ∈ 𝓝 (2 : ℂ) from
    ((Set.finite_singleton (1 : ℂ)).insert 0).isClosed.isOpen_compl.mem_nhds (by norm_num))
  have hfin (z : ℂ) : meromorphicOrderAt Λ z ≠ ⊤ :=
    hm.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (mem_univ 2) (mem_univ z)
      ((ha.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr h₂).trans_ne WithTop.zero_ne_top)
  have hs : Meromorphic (fun s => Λ (s + 1)) := fun z =>
    meromorphicAt_fun_comp_add_const_iff_meromorphicAt.mpr (hm (z + 1))
  have hq : Meromorphic (fun s => Λ s / (Λ (s + 1) * E s)) := fun z =>
    (hm z).fun_div ((hs z).fun_mul (he z).1.meromorphicAt)
  apply eventuallyEq_codiscrete_iff_forall_eventuallyEq_nhdsNE.mpr
  intro w
  have hne := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hm w)).mp (hfin w)
  have hne' := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hs w)).mp
    (by rw [meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt]; exact hfin _)
  have hr : rankOneNormalizingScalar Λ E =ᶠ[𝓝[≠] w] fun s => Λ s / (Λ (s + 1) * E s) :=
    hq.meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ w)
  filter_upwards [hne, hne', hr, hn.filter_mono (nhdsNE_le_codiscrete w),
    (nhdsNE_le_codiscrete w) (Set.finite_singleton (0 : ℂ)).compl_mem_codiscrete,
    (nhdsNE_le_codiscrete w) (Set.finite_singleton (-1 : ℂ)).compl_mem_codiscrete]
    with z hz hz' hrz hnz hz₀ hzn
  change Λ (z + 1) ≠ 0 at hz'
  change M z / rankOneNormalizingScalar Λ E z = N z at hnz
  rw [Pi.mul_apply, rankOneEntireDenominator, hoff _ (shifted_off hz₀ hzn),
    add_sub_cancel_right, ← hnz, hrz]
  have hez := (he z).2
  field_simp

/-- A representative of the completed normalization of exponential growth on
right strips suffices for the quotient criterion. -/
theorem hasRightQuotientGrowth_of_rankOne (hp : HasSimplePoleProfile Λ cond)
    (hb : IsBoundedInVerticalStrips Λ) (h₂ : Λ 2 ≠ 0)
    (he : ∀ s : ℂ, AnalyticAt ℂ E s ∧ E s ≠ 0) (hg : HasStripExponentialGrowth E)
    (hn : (fun z => M z / rankOneNormalizingScalar Λ E z) =ᶠ[codiscrete ℂ] N)
    (hN : HasRightStripExponentialGrowth N) : HasRightQuotientGrowth M := by
  obtain ⟨ha, hnz, hG⟩ := rankOneEntireDenominator_spec hp hb h₂ he hg
  have h₁ := growth_id.add (HasStripExponentialGrowth.const 1)
  have hF := HasRightStripExponentialGrowth.of_strip ((h₁.mul growth_id).mul (growth_pair hb))
  exact ⟨_, _, ha, ⟨1, hnz⟩, hG, hF.mul hN, rankOneEntireDenominator_mul hp h₂ he hn⟩

end Langlands.Global.GeneralLinearResidual

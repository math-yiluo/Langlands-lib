import Langlands.Global.Factors.CuspidalPairPoleStatement
import Mathlib.Analysis.Meromorphic.NormalForm

/-! # The pair ratio on an inverted residual interval

Mœglin–Waldspurger §III.1 uses `Λ(s) / Λ(s+1)` at the negative integer
parameter differences within one interval. The completed functional equation
reflects the open left half-plane into `Re s > 1`. The pole of the self-pair
at `0` then gives a simple zero of the ratio at `-1`.
-/

noncomputable section

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace Langlands.Global.GeneralLinearResidual

open CuspidalPairPoles (HasSimplePoleProfile)

/-- The meromorphic normal form of the shifted completed pair ratio. It fills
removable singularities of the pointwise quotient. -/
def pairNormalizingRatio (Λ : ℂ → ℂ) : ℂ → ℂ :=
  toMeromorphicNFOn (fun s => Λ s / Λ (s + 1)) univ

private theorem analyticAt_of_poleProfile {Λ : ℂ → ℂ} {cond : Prop}
    (hΛ : HasSimplePoleProfile Λ cond) {s : ℂ} (hs : s ∉ ({0, 1} : Set ℂ)) :
    AnalyticAt ℂ Λ s :=
  hΛ.1.analyticAt (((Set.finite_singleton (1 : ℂ)).insert 0).isClosed.isOpen_compl.mem_nhds hs)

private theorem meromorphic_of_poleProfile {Λ : ℂ → ℂ} {cond : Prop}
    (hΛ : HasSimplePoleProfile Λ cond) : Meromorphic Λ := by
  intro s
  by_cases hs : s ∈ ({0, 1} : Set ℂ)
  · exact (hΛ.2 s hs).1
  · exact (analyticAt_of_poleProfile hΛ hs).meromorphicAt

/-- The normalized quotient has the germ of the original quotient. -/
theorem pairNormalizingRatio_eventuallyEq {Λ : ℂ → ℂ} (hΛ : Meromorphic Λ) (s : ℂ) :
    pairNormalizingRatio Λ =ᶠ[𝓝[≠] s] (fun w => Λ w / Λ (w + 1)) := by
  have hratio : MeromorphicOn (fun w => Λ w / Λ (w + 1)) univ :=
    meromorphicOn_univ.mpr (hΛ.fun_div
      (Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr hΛ))
  exact hratio.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ s)

/-- The completed pair function on the open left half-plane is a holomorphic
unit if its reflected partner is a holomorphic unit on `Re s > 1`.
The equation is only needed as an equality off a discrete set. -/
theorem completedPair_analyticAt_and_ne_zero_of_re_lt_zero {Λ D E : ℂ → ℂ} {cond : Prop}
    (hΛ : HasSimplePoleProfile Λ cond) (hE : Continuous E) (hE0 : ∀ s, E s ≠ 0)
    (hD : ∀ s : ℂ, 1 < s.re → AnalyticAt ℂ D s ∧ D s ≠ 0)
    (heq : ∀ᶠ s in codiscrete ℂ, Λ s = E s * D (1 - s))
    {s : ℂ} (hs : s.re < 0) : AnalyticAt ℂ Λ s ∧ Λ s ≠ 0 := by
  have haway : s ∉ ({0, 1} : Set ℂ) := by
    rintro (rfl | h)
    · simp at hs
    · rw [mem_singleton_iff.mp h, Complex.one_re] at hs
      exact (by norm_num : ¬ (1 : ℝ) < 0) hs
  have hΛa := analyticAt_of_poleProfile hΛ haway
  have hsr : 1 < (1 - s).re := by
    rw [Complex.sub_re, Complex.one_re]
    linarith
  obtain ⟨hDa, hD0⟩ := hD (1 - s) hsr
  have hR : ContinuousAt (fun w : ℂ => E w * D (1 - w)) s :=
    hE.continuousAt.mul (hDa.continuousAt.comp (continuous_const.sub continuous_id).continuousAt)
  have he : Λ =ᶠ[𝓝[≠] s] (fun w => E w * D (1 - w)) :=
    heq.filter_mono (nhdsNE_le_codiscrete s)
  have hvalue := ((hΛa.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hR).mp he).eq_of_nhds
  exact ⟨hΛa, hvalue.trans_ne (mul_ne_zero (hE0 s) hD0)⟩

/-- With the completed self-pair pole at zero, the meromorphic ratio has order
one at `-1` and order zero at every other strictly negative integer. -/
theorem pairNormalizingRatio_order_at_neg_nat {Λ D E : ℂ → ℂ} {cond : Prop}
    (hΛ : HasSimplePoleProfile Λ cond) (hpole : cond)
    (hE : Continuous E) (hE0 : ∀ s, E s ≠ 0)
    (hD : ∀ s : ℂ, 1 < s.re → AnalyticAt ℂ D s ∧ D s ≠ 0)
    (heq : ∀ᶠ s in codiscrete ℂ, Λ s = E s * D (1 - s)) {j : ℕ} (hj : 0 < j) :
    meromorphicOrderAt (pairNormalizingRatio Λ) (-(j : ℂ)) = if j = 1 then 1 else 0 := by
  let z : ℂ := -(j : ℂ)
  have hm := meromorphic_of_poleProfile hΛ
  have hleft := fun s hs => completedPair_analyticAt_and_ne_zero_of_re_lt_zero hΛ hE hE0 hD heq
    (s := s) hs
  have hz : z.re < 0 := by simp [z, Complex.natCast_re, hj]
  have h0 := (hleft z hz).1.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (hleft z hz).2
  have hshift : Meromorphic (fun s : ℂ => Λ (s + 1)) :=
    Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr hm
  change meromorphicOrderAt (pairNormalizingRatio Λ) z = _
  rw [meromorphicOrderAt_congr (pairNormalizingRatio_eventuallyEq hm z)]
  change meromorphicOrderAt (Λ / (fun s : ℂ => Λ (s + 1))) z = _
  rw [meromorphicOrderAt_div (hm z) (hshift z), h0,
    meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt]
  by_cases hj1 : j = 1
  · have hzero : z + 1 = 0 := by simp [z, hj1]
    have hp := hΛ.2 0 (by simp)
    have hneg := hp.2.2.mpr hpole
    have hone : meromorphicOrderAt Λ 0 = -1 := by
      lift meromorphicOrderAt Λ 0 to ℤ using hneg.ne_top with n hn
      have hlo : (-1 : ℤ) ≤ n := WithTop.coe_le_coe.mp (hn ▸ hp.2.1)
      have hhi : n < (0 : ℤ) := WithTop.coe_lt_coe.mp (hn ▸ hneg)
      have hn' : n = -1 := by omega
      simp [hn']
    simp [hj1, hzero, hone]
  · have hn : 1 < j := by omega
    have hz' : (z + 1).re < 0 := by
      simp only [z, Complex.add_re, Complex.neg_re, Complex.natCast_re, Complex.one_re]
      have hj' : (1 : ℝ) < (j : ℝ) := by exact_mod_cast hn
      linarith
    obtain ⟨hza, hz0⟩ := hleft (z + 1) hz'
    simp [hj1, hza.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hz0]

/-- At every inverted coordinate difference within one interval the ratio is
analytic. Its value vanishes precisely at consecutive coordinates. -/
theorem pairNormalizingRatio_analyticAt_and_zero_iff {Λ D E : ℂ → ℂ} {cond : Prop}
    (hΛ : HasSimplePoleProfile Λ cond) (hpole : cond)
    (hE : Continuous E) (hE0 : ∀ s, E s ≠ 0)
    (hD : ∀ s : ℂ, 1 < s.re → AnalyticAt ℂ D s ∧ D s ≠ 0)
    (heq : ∀ᶠ s in codiscrete ℂ, Λ s = E s * D (1 - s)) {j : ℕ} (hj : 0 < j) :
    AnalyticAt ℂ (pairNormalizingRatio Λ) (-(j : ℂ)) ∧
      (pairNormalizingRatio Λ (-(j : ℂ)) = 0 ↔ j = 1) := by
  have hNF := meromorphicNFOn_toMeromorphicNFOn (fun s => Λ s / Λ (s + 1)) univ
    (mem_univ (-(j : ℂ)))
  have ho := pairNormalizingRatio_order_at_neg_nat hΛ hpole hE hE0 hD heq hj
  change MeromorphicNFAt (pairNormalizingRatio Λ) (-(j : ℂ)) at hNF
  refine ⟨hNF.meromorphicOrderAt_nonneg_iff_analyticAt.mp ?_, ?_⟩
  · rw [ho]
    split_ifs <;> simp
  · rw [← not_iff_not, ← ne_eq, ← hNF.meromorphicOrderAt_eq_zero_iff, ho]
    by_cases h : j = 1 <;> simp [h]

end Langlands.Global.GeneralLinearResidual

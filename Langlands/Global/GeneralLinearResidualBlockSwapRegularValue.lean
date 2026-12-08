import Langlands.Global.GeneralLinearResidualRankOneSign

/-! # Regular values of ordinary and completed-normalized block swaps -/

noncomputable section

open Filter Set
open scoped Topology

set_option autoImplicit false

namespace Langlands.Global.GeneralLinearResidual

open CuspidalPairPoles (HasSimplePoleProfile)

/-- The completed-normalized test evaluation, with removable singularities filled in. -/
def completedNormalizedBlockSwapValue (Λ E M : ℂ → ℂ) : ℂ → ℂ :=
  toMeromorphicNFOn (fun s => M s / rankOneNormalizingScalar Λ E s) univ

private theorem toMeromorphicNFOn_analyticAt_and_eq_of_eventuallyEq
    {f g : ℂ → ℂ} {z : ℂ} (hf : Meromorphic f) (hg : AnalyticAt ℂ g z)
    (heq : f =ᶠ[𝓝[≠] z] g) :
    AnalyticAt ℂ (toMeromorphicNFOn f univ) z ∧ toMeromorphicNFOn f univ z = g z := by
  have h : toMeromorphicNFOn f univ =ᶠ[𝓝 z] g :=
    (toMeromorphicNFOn_eq_toMeromorphicNFAt_on_nhds hf.meromorphicOn (mem_univ z)).trans
      ((toMeromorphicNFAt_eventuallyEq_nhds_congr heq).trans
        (EventuallyEq.of_eq (toMeromorphicNFAt_eq_self.mpr hg.meromorphicNFAt)))
  exact ⟨hg.congr h.symm, h.eq_of_nhds⟩

/-- Agreement of the normalized meromorphic germ with a holomorphic evaluation gives
the normalized value. When the completed scalar is a holomorphic unit, the ordinary
normal form is holomorphic with the value given by the scalar product. -/
theorem blockSwap_normalForms_at_regularScalar {Λ E M N : ℂ → ℂ} {z : ℂ}
    (hM : Meromorphic M) (hN : AnalyticAt ℂ N z)
    (hscalar : AnalyticAt ℂ (rankOneNormalizingScalar Λ E) z ∧
      rankOneNormalizingScalar Λ E z ≠ 0)
    (hEq : (fun s => M s / rankOneNormalizingScalar Λ E s) =ᶠ[𝓝[≠] z] N) :
    (AnalyticAt ℂ (completedNormalizedBlockSwapValue Λ E M) z ∧
      completedNormalizedBlockSwapValue Λ E M z = N z) ∧
    AnalyticAt ℂ (toMeromorphicNFOn M univ) z ∧
      toMeromorphicNFOn M univ z = rankOneNormalizingScalar Λ E z * N z := by
  have hr : Meromorphic (rankOneNormalizingScalar Λ E) :=
    meromorphicOn_univ.mp (meromorphicNFOn_toMeromorphicNFOn _ _).meromorphicOn
  refine ⟨toMeromorphicNFOn_analyticAt_and_eq_of_eventuallyEq (hM.fun_div hr) hN hEq, ?_⟩
  have hne : ∀ᶠ s in 𝓝 z, rankOneNormalizingScalar Λ E s ≠ 0 :=
    hscalar.1.continuousAt.eventually_ne hscalar.2
  have hprod : M =ᶠ[𝓝[≠] z] fun s => rankOneNormalizingScalar Λ E s * N s := by
    filter_upwards [hEq, hne.filter_mono nhdsWithin_le_nhds] with s hEqS hneS
    exact ((div_eq_iff hneS).mp hEqS).trans (mul_comm _ _)
  exact toMeromorphicNFOn_analyticAt_and_eq_of_eventuallyEq hM
    (hscalar.1.fun_mul hN) hprod

/-- At an equal-parameter self-pair the ordinary regular value is the negative of
the normalized evaluation, provided the normalized germ extends holomorphically. -/
theorem blockSwap_normalForms_at_equal_self_pair {Λ E M N : ℂ → ℂ} {cond : Prop}
    (hΛ : HasSimplePoleProfile Λ cond) (hpole : cond)
    (hE : ∀ s : ℂ, AnalyticAt ℂ E s ∧ E s ≠ 0)
    (hFE : ∀ᶠ s in codiscrete ℂ, Λ s = E s * Λ (1 - s))
    (hM : Meromorphic M) (hN : AnalyticAt ℂ N 0)
    (hEq : (fun s => M s / rankOneNormalizingScalar Λ E s) =ᶠ[𝓝[≠] (0 : ℂ)] N) :
    (AnalyticAt ℂ (completedNormalizedBlockSwapValue Λ E M) 0 ∧
      completedNormalizedBlockSwapValue Λ E M 0 = N 0) ∧
    AnalyticAt ℂ (toMeromorphicNFOn M univ) 0 ∧
      toMeromorphicNFOn M univ 0 = -N 0 := by
  obtain ⟨hr, hr₀⟩ := rankOneNormalizingScalar_at_zero hΛ hpole hE hFE
  have h := blockSwap_normalForms_at_regularScalar hM hN
    ⟨hr, by rw [hr₀]; exact neg_ne_zero.mpr one_ne_zero⟩ hEq
  simpa only [hr₀, neg_one_mul] using h

end Langlands.Global.GeneralLinearResidual

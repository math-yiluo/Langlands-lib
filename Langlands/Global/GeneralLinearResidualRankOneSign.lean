import Langlands.Global.Factors.CuspidalPairPoleContinuation

/-! # The self-pair scalar for the interchange at equal parameters

At zero the completed self-pair factor and its unit shift have simple poles.
The completed functional equation determines the ratio of their leading terms,
including the epsilon normalization. The resulting scalar is `-1`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Global.GeneralLinearResidual

open CuspidalPairPoles (HasSimplePoleProfile regularizeSimplePoles regularizeSimplePoles_spec)
open Filter Set
open scoped Topology

/-- The rank-one normalizing scalar of a completed pair, in meromorphic normal form.
The epsilon factor uses the convention of the completed functional equation. -/
def rankOneNormalizingScalar (Λ E : ℂ → ℂ) : ℂ → ℂ :=
  toMeromorphicNFOn (fun s => Λ s / (Λ (s + 1) * E s)) univ

/-- For a self-pair, the completed equation with the same pair on the reflected
side implies that the scalar at zero is regular and equals `-1`. -/
theorem rankOneNormalizingScalar_at_zero {Λ E : ℂ → ℂ} {cond : Prop}
    (hΛ : HasSimplePoleProfile Λ cond) (hpole : cond)
    (hE : ∀ s : ℂ, AnalyticAt ℂ E s ∧ E s ≠ 0)
    (heq : ∀ᶠ s in codiscrete ℂ, Λ s = E s * Λ (1 - s)) :
    AnalyticAt ℂ (rankOneNormalizingScalar Λ E) 0 ∧ rankOneNormalizingScalar Λ E 0 = -1 := by
  let G := regularizeSimplePoles Λ
  obtain ⟨hG, hOff, hPole⟩ := regularizeSimplePoles_spec hΛ.1
    (fun s hs => ⟨(hΛ.2 s hs).1, (hΛ.2 s hs).2.1⟩)
  have hG₁ : G 1 ≠ 0 := (hPole 1 (by simp)).mpr ((hΛ.2 1 (by simp)).2.2.mpr hpole)
  have hNear₁ : ∀ᶠ s : ℂ in 𝓝[≠] (0 : ℂ), s ≠ 1 :=
    (show ∀ᶠ s : ℂ in 𝓝 (0 : ℂ), s ≠ 1 from isOpen_ne.mem_nhds zero_ne_one).filter_mono
      nhdsWithin_le_nhds
  have hNearNegOne : ∀ᶠ s : ℂ in 𝓝[≠] (0 : ℂ), s ≠ -1 :=
    (show ∀ᶠ s : ℂ in 𝓝 (0 : ℂ), s ≠ -1 from isOpen_ne.mem_nhds (by norm_num)).filter_mono
      nhdsWithin_le_nhds
  have hNear₀ : ∀ᶠ s : ℂ in 𝓝[≠] (0 : ℂ), s ≠ 0 := self_mem_nhdsWithin
  have hFE : G =ᶠ[𝓝[≠] (0 : ℂ)] (fun s => E s * G (1 - s)) := by
    filter_upwards [heq.filter_mono (nhdsNE_le_codiscrete (0 : ℂ)), hNear₀, hNear₁]
      with s hsE hs₀ hs₁
    have h₀ : 1 - s ≠ 0 := fun h => hs₁ (sub_eq_zero.mp h).symm
    have h₁ : 1 - s ≠ 1 := fun h => hs₀ (by linear_combination -h)
    change regularizeSimplePoles Λ s = E s * regularizeSimplePoles Λ (1 - s)
    rw [hOff s (by simp [hs₀, hs₁]), hOff (1 - s) (by simp [h₀, h₁]), hsE]
    ring
  have hG₀a := hG 0 (mem_univ (0 : ℂ))
  have hG₁a := hG 1 (mem_univ (1 : ℂ))
  have hRef : AnalyticAt ℂ (fun s => G (1 - s)) 0 :=
    AnalyticAt.comp_of_eq hG₁a (f := fun s : ℂ => 1 - s) (by fun_prop) (by simp)
  have hFEC : ContinuousAt (fun s => E s * G (1 - s)) 0 :=
    (hE 0).1.continuousAt.mul hRef.continuousAt
  have hvalue : G 0 = E 0 * G 1 := by
    simpa only [sub_zero] using
      ((hG₀a.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hFEC).mp hFE).eq_of_nhds
  let H (s : ℂ) := (s + 1) * G s / ((s - 1) * (E s * G (s + 1)))
  have hShift : AnalyticAt ℂ (fun s => G (s + 1)) 0 :=
    AnalyticAt.comp_of_eq hG₁a (f := fun s : ℂ => s + 1) (by fun_prop) (by simp)
  have hH : AnalyticAt ℂ H 0 := by
    have hNum : AnalyticAt ℂ (fun s : ℂ => (s + 1) * G s) 0 :=
      (show AnalyticAt ℂ (fun s : ℂ => s + 1) 0 by fun_prop).fun_mul hG₀a
    have hDen : AnalyticAt ℂ (fun s : ℂ => (s - 1) * (E s * G (s + 1))) 0 :=
      (show AnalyticAt ℂ (fun s : ℂ => s - 1) 0 by fun_prop).fun_mul
        ((hE 0).1.fun_mul hShift)
    refine hNum.fun_div hDen ?_
    simp [(hE 0).2, hG₁]
  have hH₀ : H 0 = -1 := by
    have h : E 0 * G 1 ≠ 0 := mul_ne_zero (hE 0).2 hG₁
    simp only [H, zero_add, one_mul, zero_sub, neg_one_mul, hvalue, div_neg]
    rw [div_self h]
  have hGShift : ∀ᶠ s : ℂ in 𝓝[≠] (0 : ℂ), G (s + 1) ≠ 0 := by
    have hC := hShift.continuousAt.eventually_ne (show G (0 + 1) ≠ 0 by simpa using hG₁)
    exact hC.filter_mono nhdsWithin_le_nhds
  let r (s : ℂ) := Λ s / (Λ (s + 1) * E s)
  have hEq : r =ᶠ[𝓝[≠] (0 : ℂ)] H := by
    filter_upwards [hNear₀, hNear₁, hNearNegOne, hGShift] with s hs₀ hs₁ hsNegOne hGz
    have hs'₀ : s + 1 ≠ 0 := fun h => hsNegOne (by linear_combination h)
    have hs'₁ : s + 1 ≠ 1 := fun h => hs₀ (by linear_combination h)
    have hOff₁ : G s = s * (s - 1) * Λ s := hOff s (by simp [hs₀, hs₁])
    have hOff₂ : G (s + 1) = (s + 1) * s * Λ (s + 1) := by
      simpa only [add_sub_cancel_right] using hOff (s + 1) (by simp [hs'₀, hs'₁])
    have hΛ₁ : Λ (s + 1) ≠ 0 := fun h => hGz (by simp only [hOff₂, h, mul_zero])
    dsimp only [r, H]
    rw [hOff₁, hOff₂]
    field_simp [hs₀, sub_ne_zero.mpr hs₁, hs'₀, hΛ₁, (hE s).2]
  have hΛm : Meromorphic Λ := by
    intro s
    by_cases hs : s ∈ ({0, 1} : Set ℂ)
    · exact (hΛ.2 s hs).1
    · have hOpen : IsOpen ({0, 1} : Set ℂ)ᶜ :=
        ((Set.finite_singleton (1 : ℂ)).insert 0).isClosed.isOpen_compl
      exact (hΛ.1.analyticAt (hOpen.mem_nhds hs)).meromorphicAt
  have hr : MeromorphicOn r univ := meromorphicOn_univ.mpr (hΛm.fun_div
    ((Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr hΛm).fun_mul
      (fun s => (hE s).1.meromorphicAt)))
  have heNF : rankOneNormalizingScalar Λ E =ᶠ[𝓝 (0 : ℂ)] H := by
    change toMeromorphicNFOn r univ =ᶠ[𝓝 (0 : ℂ)] H
    exact (toMeromorphicNFOn_eq_toMeromorphicNFAt_on_nhds hr (mem_univ 0)).trans
      ((toMeromorphicNFAt_eventuallyEq_nhds_congr hEq).trans
        (EventuallyEq.of_eq (toMeromorphicNFAt_eq_self.mpr hH.meromorphicNFAt)))
  exact ⟨hH.congr heNF.symm, heNF.eq_of_nhds.trans hH₀⟩

end Langlands.Global.GeneralLinearResidual

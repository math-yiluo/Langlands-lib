import Langlands.Global.Factors.CuspidalPairBoundaryNonvanishingUniverseZeroProof
import Langlands.Global.Factors.CuspidalPairCompletedRightNonvanishing
import Mathlib.Topology.MetricSpace.Thickening
import Langlands.Global.Factors.CuspidalPairPoleProfileMeromorphy

/-! # Completed cuspidal pair nonvanishing near the right boundary -/

noncomputable section

open Complex Filter Metric NumberField Set
open scoped Topology

set_option autoImplicit false

universe u uQ

namespace Langlands.Global.CuspidalPairPoles

open Automorphic (CuspidalOperatorRealization CuspidalSpectralPresentation)
open CuspidalPairFunctionalEquation (HasIrreducibleAdmissibleComponents)
open LocalFactor.Archimedean

/-- Nonpositive meromorphic order to the right of `1 - η` with ordinate
bounded in absolute value by `T`. Poles are allowed. -/
def HasRightNonvanishingStrip (Λ : ℂ → ℂ) (T η : ℝ) : Prop :=
  ∀ s : ℂ, 1 - η < s.re → |s.im| ≤ T → meromorphicOrderAt Λ s ≤ 0

variable {F : Type u} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
  {r t : ℕ} {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}
  {P : CuspidalSpectralPresentation.{u, uQ} T} {P' : CuspidalSpectralPresentation.{u, uQ} T'}
  {h : HasIrreducibleAdmissibleComponents P} {h' : HasIrreducibleAdmissibleComponents P'}

/-- Restoring the omitted local factors preserves nonpositive order on
the boundary line `Re s = 1`. -/
theorem completedPair_meromorphicOrderAt_nonpos_on_one_line
    (hT : IsTrivialOnSplitCentre T) (hT' : IsTrivialOnSplitCentre T')
    (c : FinitePairLChoice P P' h h')
    (dR dR' : {v : InfinitePlace F // v.IsReal} → List RealBlock)
    (dC dC' : {v : InfinitePlace F // v.IsComplex} → List ComplexCharacterData)
    {Λ : ℂ → ℂ} (hΛ : Meromorphic Λ)
    (hc : c.IsCompletedLFunction (archimedeanPairProduct dR dR' dC dC') Λ) (y : ℝ) :
    meromorphicOrderAt Λ (1 + y * I) ≤ 0 := by
  classical
  let S := P.exceptional ∪ P'.exceptional
  have hP : P.exceptional ⊆ S := Finset.subset_union_left
  have hP' : P'.exceptional ⊆ S := Finset.subset_union_right
  obtain ⟨⟨L, hL⟩, hboundary⟩ := cuspidalPairBoundaryNonvanishing.{u, uQ}
    F r t T T' (cuspidalSplitCentreUnitaryCentralCharacter F r T hT)
    (cuspidalSplitCentreUnitaryCentralCharacter F t T' hT') P P' S hP hP'
  let s : ℂ := 1 + y * I
  let D := omittedPairDenominator c S dR dR' dC dC'
  have hD : AnalyticAt ℂ D s := analyticAt_omittedPairDenominator c S dR dR' dC dC' s
  have heq : (fun z => D z * Λ z) =ᶠ[𝓝[≠] s] L :=
    omittedPairDenominator_mul_meromorphicEq_partial c S hP hP' dR dR' dC dC' hΛ hc hL s
  have horders := meromorphicOrderAt_congr heq
  change meromorphicOrderAt (D * Λ) s = meromorphicOrderAt L s at horders
  rw [meromorphicOrderAt_mul hD.meromorphicAt (hΛ s)] at horders
  exact (le_add_of_nonneg_left hD.meromorphicOrderAt_nonneg).trans
    (horders.trans_le (hboundary L hL y))

/-- On each bounded ordinate range the completed pair has a nonvanishing
strip extending to the left of `Re s = 1`. -/
theorem completedPair_exists_rightNonvanishingStrip
    (hT : IsTrivialOnSplitCentre T) (hT' : IsTrivialOnSplitCentre T')
    (c : FinitePairLChoice P P' h h')
    (dR dR' : {v : InfinitePlace F // v.IsReal} → List RealBlock)
    (dC dC' : {v : InfinitePlace F // v.IsComplex} → List ComplexCharacterData)
    {Λ : ℂ → ℂ} {cond : Prop} (hΛ : HasSimplePoleProfile Λ cond)
    (hc : c.IsCompletedLFunction (archimedeanPairProduct dR dR' dC dC') Λ) (B : ℝ) :
    ∃ η : ℝ, 0 < η ∧ η < 1 / 2 ∧ HasRightNonvanishingStrip Λ B η := by
  have hright {s : ℂ} (hs : 1 < s.re) : meromorphicOrderAt Λ s = 0 := by
    obtain ⟨ha, hn⟩ := completedPair_analyticAt_and_ne_zero_of_one_lt_re
      hT hT' c dR dR' dC dC' hΛ hc hs
    exact ha.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hn
  have hm := hΛ.meromorphic
  have hfinite (s : ℂ) : meromorphicOrderAt Λ s ≠ ⊤ :=
    hm.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (mem_univ (2 : ℂ)) (mem_univ s) (by rw [hright (s := 2) (by norm_num)]; exact WithTop.zero_ne_top)
  let R := toMeromorphicNFOn Λ⁻¹ univ
  have hR (s : ℂ) : AnalyticAt ℂ R s ↔ meromorphicOrderAt Λ s ≤ 0 := by
    have hinv : MeromorphicOn Λ⁻¹ univ := (fun z _ => (hm z).inv)
    change AnalyticAt ℂ (toMeromorphicNFOn Λ⁻¹ univ) s ↔ _
    rw [← ((meromorphicNFOn_toMeromorphicNFOn Λ⁻¹ univ) (mem_univ s)).meromorphicOrderAt_nonneg_iff_analyticAt,
      meromorphicOrderAt_toMeromorphicNFOn hinv (mem_univ s), meromorphicOrderAt_inv]
    lift meromorphicOrderAt Λ s to ℤ using hfinite s with n
    rw [← WithTop.LinearOrderedAddCommGroup.coe_neg]
    exact_mod_cast neg_nonneg
  let K := (fun y : ℝ => (1 : ℂ) + y * I) '' Icc (-B) B
  have hK : IsCompact K := isCompact_Icc.image (by fun_prop)
  let U := {s : ℂ | AnalyticAt ℂ R s}
  have hU : IsOpen U := isOpen_analyticAt ℂ R
  have hKU : K ⊆ U := by
    rintro _ ⟨y, _, rfl⟩
    exact (hR _).mpr (completedPair_meromorphicOrderAt_nonpos_on_one_line
      hT hT' c dR dR' dC dC' hm hc y)
  obtain ⟨ε, hε, hsub⟩ := hK.exists_cthickening_subset_open hU hKU
  let η := min ε (1 / 4)
  refine ⟨η, lt_min hε (by norm_num), (min_le_right _ _).trans_lt (by norm_num), ?_⟩
  intro s hs hB
  by_cases hsr : 1 < s.re
  · exact (hright hsr).le
  let s₀ : ℂ := 1 + s.im * I
  have hs₀K : s₀ ∈ K := ⟨s.im, abs_le.mp hB, rfl⟩
  have hdist : dist s s₀ = |s.re - 1| := by
    have he : s - s₀ = (↑(s.re - 1) : ℂ) := by
      apply Complex.ext <;> simp [s₀, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]
    rw [dist_eq_norm, he, Complex.norm_real, Real.norm_eq_abs]
  have hdist_le : dist s s₀ ≤ ε := by
    rw [hdist, abs_of_nonpos (sub_nonpos.mpr (le_of_not_gt hsr))]
    have hη : η ≤ ε := min_le_left _ _
    linarith
  exact (hR s).mp (hsub (mem_cthickening_of_dist_le s s₀ ε K hs₀K hdist_le))

end Langlands.Global.CuspidalPairPoles

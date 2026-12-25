import Langlands.Stabilization.Local.WeightedReal.RootComparison
import Langlands.LinearAlgebra.GMFamilySplittingDisplacement
import Langlands.LinearAlgebra.GMFamiliesRoots
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.Ring.GeomSum

/-! # Smooth residual products for real weighted orbital integrals -/

noncomputable section

open Classical Filter Langlands.GMFamily Langlands.Stabilization.Local.Weighted
open scoped RealInnerProductSpace ContDiff Topology

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

lemma multipleScale_pos {n : ℕ} (hn : 0 < n) (x : ℝ) : 0 < multipleScale n x := by
  exact Finset.sum_pos (fun i _ => mul_pos (pow_pos (Real.exp_pos _) i)
    (pow_pos (Real.exp_pos _) _)) ⟨0, Finset.mem_range.mpr hn⟩

@[simp] lemma multipleScale_zero (n : ℕ) : multipleScale n 0 = n := by
  simp [multipleScale]

lemma multipleScale_smooth (n : ℕ) : ContDiff ℝ ∞ (multipleScale n) := by
  unfold multipleScale
  apply ContDiff.sum
  intro i _
  exact (contDiff_id.exp.pow i).mul (contDiff_id.neg.exp.pow _)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

lemma residualBase_pos (I : Finset V) (H δ : V) : 0 < residualBase I H δ := by
  unfold residualBase
  split
  · rename_i h
    exact multipleScale_pos h.choose_spec.2.1 _
  · exact one_pos

lemma residualBase_smooth (I : Finset V) (δ : V) :
    ContDiff ℝ ∞ (fun H => residualBase I H δ) := by
  unfold residualBase
  by_cases h : ∃ p : V × ℕ, p.1 ∈ I ∧ 0 < p.2 ∧ δ = p.2 • p.1
  · simp only [dite_eq_left h]
    exact (multipleScale_smooth _).comp (innerSL ℝ h.choose.1).contDiff
  · simp only [dite_eq_right h]
    exact contDiff_const

lemma expRootBase_ne {H α : V} (h : ⟪α, H⟫ ≠ 0) : expRootBase H α ≠ 0 := by
  apply abs_ne_zero.mpr
  rw [sub_ne_zero, Ne, Real.exp_eq_exp]
  exact fun he => h (by linarith)

lemma expRootBase_nsmul (H α : V) {n : ℕ} (hn : 0 < n) :
    expRootBase H (n • α) = multipleScale n ⟪α, H⟫ * expRootBase H α := by
  unfold expRootBase
  rw [← Nat.cast_smul_eq_nsmul ℝ, real_inner_smul_left, ← mul_neg,
    Real.exp_nat_mul, Real.exp_nat_mul, ← geom_sum₂_mul, abs_mul]
  exact congrArg (· * _) (abs_of_pos (multipleScale_pos hn _))

variable {T I : Finset V}

lemma residualBase_nsmul (hI : IndivisibleSystem T I) {α : V} (ha : α ∈ I)
    {n : ℕ} (hn : 0 < n) (hT : n • α ∈ T) (H : V) :
    residualBase I H (n • α) = multipleScale n ⟪α, H⟫ := by
  have h : ∃ p : V × ℕ, p.1 ∈ I ∧ 0 < p.2 ∧ n • α = p.2 • p.1 := ⟨(α, n), ha, hn, rfl⟩
  rw [residualBase, dite_eq_left h]
  obtain ⟨hb, hm, he⟩ := h.choose_spec
  have heq : h.choose.1 = α := (hI.2.2 _ hT).unique
    ⟨hb, Finset.mem_filter.mpr ⟨hT, _, hm, he⟩⟩
    ⟨ha, Finset.mem_filter.mpr ⟨hT, n, hn, rfl⟩⟩
  have ha0 : α ≠ 0 := fun he => hI.1 (he ▸ hI.2.1 ha)
  rw [heq] at he ⊢
  have hm' : (n : ℝ) = h.choose.2 := by
    apply smul_left_injective ℝ ha0
    simpa only [Nat.cast_smul_eq_nsmul] using he
  rw [← Nat.cast_injective (R := ℝ) hm']

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E}

theorem residualProduct_smooth (a : Submodule ℝ E) (I : Finset a) (d : a → a) (S : Finset E) :
    ContDiff ℝ ∞ (fun z : a × StrongDual ℝ a => correctionFamily a d (residualBase I z.1) S z.2) := by
  unfold correctionFamily
  apply contDiff_prod
  intro δ _
  unfold rootCorrection
  apply ContDiff.cexp
  apply ContDiff.mul
  · exact Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul (contDiff_snd.clm_apply contDiff_const) :
        ContDiff ℝ ∞ (fun z : a × StrongDual ℝ a => (2 : ℝ)⁻¹ * z.2 (d δ)))
  · apply contDiff_const.mul
    exact Complex.ofRealCLM.contDiff.comp
      (((residualBase_smooth I δ).log (fun H => (residualBase_pos I H δ).ne')).comp contDiff_fst)

omit [InnerProductSpace ℝ V] in
lemma multiples_disjoint (hI : IndivisibleSystem T I) {J : Finset V} (hJ : J ⊆ I) :
    Set.PairwiseDisjoint (↑J) (positiveMultiples T) := by
  intro α hα β hβ hne
  refine Finset.disjoint_left.mpr fun δ ha hb => hne ?_
  exact (hI.2.2 δ (Finset.mem_filter.mp ha).1).unique ⟨hJ hα, ha⟩ ⟨hJ hβ, hb⟩

private lemma multiple_pos_iff {δ α : V} (h : δ ∈ positiveMultiples T α) (H : V) :
    0 < ⟪δ, H⟫ ↔ 0 < ⟪α, H⟫ := by
  obtain ⟨_, n, hn, rfl⟩ := Finset.mem_filter.mp h
  rw [← Nat.cast_smul_eq_nsmul ℝ, real_inner_smul_left]
  exact mul_pos_iff_of_pos_left (by exact_mod_cast hn)

lemma restrictedRoots_multiples {I : Finset a}
    (hI : IndivisibleSystem ((restrictedRoots a R).erase 0) I) (x : a) :
    restrictedRoots a (posSet R x) =
      (I.filter fun α => 0 < ⟪α, x⟫).biUnion (positiveMultiples ((restrictedRoots a R).erase 0)) := by
  ext δ
  constructor
  · intro hd
    obtain ⟨γ, hg, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hr, hp⟩ := Finset.mem_filter.mp hg
    have hx : 0 < ⟪restrictedRoot a γ, x⟫ := by rwa [inner_restrictedRoot_subtype]
    have hn : restrictedRoot a γ ≠ 0 := by
      intro he
      simp [he] at hx
    have ht := Finset.mem_erase.mpr ⟨hn, show restrictedRoot a γ ∈ restrictedRoots a R from
      Finset.mem_image.mpr ⟨γ, hr, rfl⟩⟩
    obtain ⟨α, ⟨ha, hm⟩, _⟩ := hI.2.2 _ ht
    exact Finset.mem_biUnion.mpr ⟨α, Finset.mem_filter.mpr
      ⟨ha, (multiple_pos_iff hm x).mp hx⟩, hm⟩
  · intro hd
    obtain ⟨α, ha, hm⟩ := Finset.mem_biUnion.mp hd
    have hp := (multiple_pos_iff hm x).mpr (Finset.mem_filter.mp ha).2
    obtain ⟨γ, hr, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hm).1)
    rw [inner_restrictedRoot_subtype] at hp
    exact Finset.mem_image.mpr ⟨γ, Finset.mem_filter.mpr ⟨hr, hp⟩, rfl⟩

omit [FiniteDimensional ℝ E] in
theorem cancel_multiple_factors {T I : Finset a} (hI : IndivisibleSystem T I)
    (d : a → a) {α : a} (ha : α ∈ I) (hd : ∑ δ ∈ positiveMultiples T α, d δ = 0)
    {H : a} (hH : H ∈ regularHeights T) (Λ : StrongDual ℝ a) :
    ∏ δ ∈ positiveMultiples T α, rootCorrection a d (expRootBase H) δ Λ =
    ∏ δ ∈ positiveMultiples T α, rootCorrection a d (residualBase I H) δ Λ := by
  have hb := expRootBase_ne (hH α (hI.2.1 ha))
  let u : ℂ := Complex.I * Real.log (expRootBase H α)
  have hu : ∏ δ ∈ positiveMultiples T α, Complex.exp (Λ (d δ) * u) = 1 := by
    rw [← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_sum, ← map_sum, hd]
    simp
  calc
    _ = ∏ δ ∈ positiveMultiples T α,
        rootCorrection a d (residualBase I H) δ Λ * Complex.exp (Λ (d δ) * u) := by
      refine Finset.prod_congr rfl fun δ hm => ?_
      obtain ⟨ht, n, hn, rfl⟩ := Finset.mem_filter.mp hm
      have he : expRootBase H (n • α) = residualBase I H (n • α) * expRootBase H α := by
        rw [residualBase_nsmul hI ha hn ht, expRootBase_nsmul H α hn]
      unfold rootCorrection u
      rw [he, Real.log_mul (residualBase_pos _ _ _).ne' hb, Complex.ofReal_add, mul_add,
        mul_add, Complex.exp_add]
    _ = _ := by rw [Finset.prod_mul_distrib, hu, mul_one]

theorem correction_eq_residual {I : Finset a}
    (hI : IndivisibleSystem ((restrictedRoots a R).erase 0) I) {d : a → a}
    (hd : ∀ α ∈ I, ∑ δ ∈ positiveMultiples ((restrictedRoots a R).erase 0) α, d δ = 0)
    {S : Finset E} (hS : S ∈ parabolics R a) {H : a}
    (hH : H ∈ regularHeights ((restrictedRoots a R).erase 0)) :
    correctionFamily a d (expRootBase H) S = correctionFamily a d (residualBase I H) S := by
  obtain ⟨_, x, hx, rfl⟩ := Finset.mem_filter.mp hS
  let y : a := ⟨x, hx.1⟩
  have he : restrictedRoots a (posSet R x) = _ := restrictedRoots_multiples hI y
  have hdis := multiples_disjoint hI (Finset.filter_subset (fun α => 0 < ⟪α, y⟫) I)
  funext Λ
  unfold correctionFamily
  rw [he, Finset.prod_biUnion hdis, Finset.prod_biUnion hdis]
  refine Finset.prod_congr rfl fun α hα => ?_
  have ha := (Finset.mem_filter.mp hα).1
  exact cancel_multiple_factors hI d ha (hd α ha) hH _

/-- For fixed parameter, the face sum uses only finitely many projected evaluations. -/
theorem tendsto_dPrime_fixed {X : Type*} {l : Filter X}
    {c : X → Finset E → StrongDual ℝ a → ℂ} {r : Finset E → StrongDual ℝ a → ℂ}
    (h : ∀ S ∈ parabolics R a, ∀ Λ, Tendsto (fun x => c x S Λ) l (𝓝 (r S Λ)))
    (Q : Finset E) (Λ : StrongDual ℝ a) :
    Tendsto (fun x => dPrime R a (c x) Q Λ) l (𝓝 (dPrime R a r Q Λ)) := by
  unfold dPrime
  refine tendsto_finsetSum _ fun S _ => ?_
  refine ((tendsto_const_nhds.mul ?_).mul tendsto_const_nhds).mul tendsto_const_nhds
  unfold famRestrict
  by_cases he : ∃ P ∈ parabolics R a, S ⊆ P
  · simp only [dite_eq_left he]
    exact h _ he.choose_spec.1 _
  · simp only [dite_eq_right he]
    exact tendsto_const_nhds

theorem rootComparison (R : Finset E) (a : Submodule ℝ E) (I : Finset a) (d : a → a) :
    RootComparisonStatement R a I d := by
  unfold RootComparisonStatement
  intro T hI hd c r l
  have hc (S) (hS : S ∈ parabolics R a) (Λ : StrongDual ℝ a) :
      Tendsto (fun H => c H S Λ) l (𝓝 (r 0 S Λ)) := by
    have hpair : Continuous (fun H : a => (H, Λ)) := continuous_id.prodMk continuous_const
    have hr := (residualProduct_smooth a I d S).continuous.comp hpair
    simp only [Function.comp_def] at hr
    refine (hr.continuousWithinAt (x := 0) (s := regularHeights T)).tendsto.congr' ?_
    exact eventually_mem_nhdsWithin.mono fun H hH =>
      congrFun (correction_eq_residual hI hd hS hH).symm Λ
  refine ⟨mem_closure_iff_nhdsWithin_neBot.mp (dense_inner_ne_zero T hI.1 0), ?_, ?_,
    tendsto_dPrime_fixed hc⟩
  · intro α ha n hn ht
    constructor
    · simp [residualBase_nsmul hI ha hn ht]
    · intro H
      rw [residualBase_nsmul hI ha hn ht, expRootBase_nsmul H α hn]
  · exact fun S hS => ⟨residualProduct_smooth a I d S,
      fun _ hH => correction_eq_residual hI hd hS hH, hc S hS⟩

end Langlands.Stabilization.Local.WeightedReal

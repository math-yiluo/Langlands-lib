import Langlands.Geometry.Building.KPOptimalPointDominationStatement

/-!
# Optimal-point domination of Lie lattices in one apartment

We prove the apartment restriction of Kaletha–Prasad Lemma 13.4.4 by preserving the affine
root inequalities at the nonnegative cutoff used by the real-depth Lie filtration.
-/

universe u

namespace Langlands.Geometry.Building

open AffineRootSystem AffineRootSystem.GalleryGeometry
open ParahoricBuildingData.LieFiltrationData

section AffineRoots

variable {V A : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V A]
  {Ψ : Set (A →ᵃ[ℝ] ℝ)}

private theorem sub_rootPeriod_mem (hΨ : IsAffineRootSystemWithRankZero Ψ)
    (hperiod : rootPeriod Ψ ∈ rationalRootPeriods Ψ) {θ : A →ᵃ[ℝ] ℝ} (hθ : θ ∈ Ψ) :
    θ - AffineMap.const ℝ A (rootPeriod Ψ) ∈ Ψ := by
  have h := hΨ.add_intCast_mul_mem hperiod.2.2 hθ (-1)
  convert h using 1
  ext x
  change θ x - rootPeriod Ψ = θ x + (((-1 : ℤ) : ℝ) * rootPeriod Ψ)
  norm_num [sub_eq_add_neg]

private theorem exists_positiveRootBelowPeriod_shift (hΨ : IsAffineRootSystemWithRankZero Ψ)
    (hperiod : rootPeriod Ψ ∈ rationalRootPeriods Ψ) {c : A} (hc : IsRegular Ψ c)
    {ψ : A →ᵃ[ℝ] ℝ} (hψ : ψ ∈ Ψ) :
    ∃ θ ∈ positiveRootsBelowPeriod Ψ c, ∃ n : ℤ,
      ∀ x : A, ψ x = θ x + (n : ℝ) * rootPeriod Ψ := by
  let ℓ := rootPeriod Ψ
  have hℓ : 0 < ℓ := hperiod.1
  let n : ℤ := ⌊ψ c / ℓ⌋
  let θ := ψ + AffineMap.const ℝ A (-(n : ℝ) * ℓ)
  have hθ : θ ∈ Ψ := by
    simpa only [θ, Int.cast_neg] using hΨ.add_intCast_mul_mem hperiod.2.2 hψ (-n)
  have hθeval (x : A) : θ x = ψ x - (n : ℝ) * ℓ := by
    change ψ x + -(n : ℝ) * ℓ = _
    ring
  have hθ0 : 0 < θ c := by
    refine lt_of_le_of_ne ?_ (hc θ hθ).symm
    rw [hθeval]
    exact sub_nonneg.mpr ((le_div_iff₀ hℓ).mp (Int.floor_le (ψ c / ℓ)))
  have hθℓ : θ c < ℓ := by
    have h := (div_lt_iff₀ hℓ).mp (Int.lt_floor_add_one (ψ c / ℓ))
    rw [hθeval]
    linarith only [h]
  have hshift := sub_rootPeriod_mem hΨ hperiod hθ
  have hneg : (θ - AffineMap.const ℝ A ℓ) c < 0 := sub_neg.mpr hθℓ
  refine ⟨θ, ⟨⟨hθ, fun y hy => ?_⟩, fun y hy => ?_⟩, n, fun x => ?_⟩
  · have hs := hy θ hθ
    rwa [sign_pos hθ0, eq_comm, sign_eq_one_iff] at hs
  · have hs := hy _ hshift
    rwa [sign_neg hneg, eq_comm, sign_eq_neg_one_iff] at hs
  · rw [hθeval, sub_add_cancel]

private theorem positiveRootBelowPeriod_bounds (hΨ : IsAffineRootSystemWithRankZero Ψ)
    (hperiod : rootPeriod Ψ ∈ rationalRootPeriods Ψ) {c x : A} (hx : x ∈ facetClosure Ψ c)
    {θ : A →ᵃ[ℝ] ℝ} (hθ : θ ∈ positiveRootsBelowPeriod Ψ c) :
    0 ≤ θ x ∧ θ x ≤ rootPeriod Ψ := by
  obtain ⟨hpos, hlt⟩ := mem_positiveRootsBelowPeriod_apply hθ
  have hθΨ := positiveRootsBelowPeriod_subset c hθ
  have hshift := sub_rootPeriod_mem hΨ hperiod hθΨ
  have hneg : (θ - AffineMap.const ℝ A (rootPeriod Ψ)) c < 0 := sub_neg.mpr hlt
  constructor
  · rcases hx θ hθΨ with hs | hs
    · exact (sign_eq_zero_iff.mp hs).ge
    · exact (sign_eq_one_iff.mp (hs.trans (sign_pos hpos))).le
  · apply sub_nonpos.mp
    change (θ - AffineMap.const ℝ A (rootPeriod Ψ)) x ≤ 0
    rcases hx _ hshift with hs | hs
    · exact (sign_eq_zero_iff.mp hs).le
    · exact (sign_eq_neg_one_iff.mp (hs.trans (sign_neg hneg))).le

private theorem exists_optimalPoint_preserving_root_threshold
    (hΨ : IsAffineRootSystemWithRankZero Ψ) (hperiod : rootPeriod Ψ ∈ rationalRootPeriods Ψ)
    {c z : A} (hc : IsRegular Ψ c) (hz : z ∈ facetClosure Ψ c)
    (choosePoint : OptimalPointChoice Ψ c)
    (hfin : (positiveRootsBelowPeriod Ψ c).Finite)
    (hne : (positiveRootsBelowPeriod Ψ c).Nonempty) (t : ℝ) :
    ∃ S : OptimalPointSubset Ψ c, ∀ ψ ∈ Ψ, t ≤ ψ z → t ≤ ψ (choosePoint S).val := by
  classical
  let ℓ := rootPeriod Ψ
  have hℓ : 0 < ℓ := hperiod.1
  let k : ℤ := ⌈t / ℓ⌉ - 1
  have hcutLower : (k : ℝ) * ℓ < t :=
    (lt_div_iff₀ hℓ).mp (Int.lt_ceil.1 (show k < ⌈t / ℓ⌉ from sub_lt_self _ zero_lt_one))
  have hcutUpper : t ≤ ((k : ℝ) + 1) * ℓ := by
    apply (div_le_iff₀ hℓ).mp
    simpa only [k, Int.cast_sub, Int.cast_one, sub_add_cancel] using Int.le_ceil (t / ℓ)
  let critical := hfin.toFinset.filter (fun θ => t ≤ θ z + (k : ℝ) * ℓ)
  have mem_critical {θ : A →ᵃ[ℝ] ℝ} :
      θ ∈ critical ↔ θ ∈ positiveRootsBelowPeriod Ψ c ∧ t ≤ θ z + (k : ℝ) * ℓ := by
    simp [critical]
  obtain ⟨S, hpreserve⟩ :
      ∃ S : OptimalPointSubset Ψ c, ∀ θ ∈ critical, t ≤ θ (choosePoint S).val + (k : ℝ) * ℓ := by
    by_cases h : critical.Nonempty
    · let S : OptimalPointSubset Ψ c := ⟨critical, h, fun _ hθ => (mem_critical.mp hθ).1⟩
      obtain ⟨-, -, -, -, hmax, -⟩ := isOptimalPointFor_iff.mp (choosePoint S).property
      obtain ⟨φ, hφ, hcompare⟩ := hmax z hz
      exact ⟨S, fun θ hθ => (mem_critical.mp hφ).2.trans (add_le_add (hcompare θ hθ) le_rfl)⟩
    · obtain ⟨θ, hθ⟩ := hne
      refine ⟨⟨{θ}, Finset.singleton_nonempty _, ?_⟩, fun φ hφ => (h ⟨φ, hφ⟩).elim⟩
      intro φ hφ
      rwa [Finset.mem_singleton.mp hφ]
  refine ⟨S, fun ψ hψ hψz => ?_⟩
  obtain ⟨θ, hθ, n, heval⟩ := exists_positiveRootBelowPeriod_shift hΨ hperiod hc hψ
  rw [heval] at hψz ⊢
  have hkn : k ≤ n := by
    by_contra! h
    have hn : n + 1 ≤ k := by omega
    have hn' : (n : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hn
    have hmul := mul_le_mul_of_nonneg_right hn' hℓ.le
    have hθle := (positiveRootBelowPeriod_bounds hΨ hperiod hz hθ).2
    linarith only [hcutLower, hψz, hmul, hθle]
  rcases eq_or_lt_of_le hkn with rfl | hkn
  · exact hpreserve θ (mem_critical.mpr ⟨hθ, hψz⟩)
  · have hn : k + 1 ≤ n := by omega
    have hn' : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
    have hmul := mul_le_mul_of_nonneg_right hn' hℓ.le
    have hθ0 :=
      (positiveRootBelowPeriod_bounds hΨ hperiod (choosePoint S).property.mem_facetClosure hθ).1
    linarith only [hcutUpper, hmul, hθ0]

end AffineRoots

/-- Every real-depth Lie lattice on a closed chamber is contained in the same-depth lattice
at one of the chosen optimal points for that chamber. -/
theorem apartmentOptimalPointDomination : ApartmentOptimalPointDominationStatement.{u} := by
  intro F _ _ _ _ G _ P L c hc hne choosePoint z hz s
  let B := P.toValuationBuildingData
  let t := shiftedIndex s
  obtain ⟨hfin, hstrip⟩ := B.positiveRootsBelowPeriod_affineRoots_finite_nonempty hne hc
  obtain ⟨S, hS⟩ := exists_optimalPoint_preserving_root_threshold
    B.isAffineRootSystemWithRankZero_affineRoots (B.isLeast_rootPeriod_affineRoots hne).1
    hc hz choosePoint hfin hstrip (t : ℝ)
  have hle : L.lieFiltration z t ≤ L.lieFiltration (choosePoint S).val t := by
    change (L.centralizerLieImage t ⊔ ⨆ (ψ : P.affineRoots) (_ : (t : ℝ) ≤ ψ.1 z),
      L.affineRootLie ψ) ≤ _
    exact sup_le (L.centralizerLieImage_le_lieFiltration _ _)
      (iSup₂_le fun ψ hψ => L.affineRootLie_le_lieFiltration ψ (hS ψ.1 ψ.2 hψ))
  refine ⟨S, fun X hX => ?_⟩
  rw [L.mem_lieFiltrationReal] at hX ⊢
  exact fun a ha => hle (hX a ha)

end Langlands.Geometry.Building

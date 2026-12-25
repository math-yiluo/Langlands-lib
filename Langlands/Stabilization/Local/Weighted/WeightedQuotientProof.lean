import Langlands.Stabilization.Local.Weighted.WeightedQuotientStatement

/-! # Factoring the weighted sum through geometric transfer -/

open Classical Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm

namespace Langlands.Stabilization.Local.Weighted

universe u v

variable {A B : Tests.{u,v}} {W : Type*} [Group W] [TopologicalSpace W]
  {ι : Type*} [Fintype ι] (E : ι → WeightedTransfer A W)
  (U : ∀ i, Submodule ℂ (Dist (E i).target)) (I : ∀ i, Dist (E i).target →ₗ[ℂ] Dist B)

theorem weightedFamilySum_single (i : ι) (δ : U i) :
    weightedFamilySum E U I (Pi.single i δ) = I i δ := by
  rw [weightedFamilySum, LinearMap.sum_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

theorem endoscopicIntegral_transfer
    (hk : LinearMap.ker (leviTransferSum E U) ≤ LinearMap.ker (weightedFamilySum E U I))
    (d : ∀ i, U i) : endoscopicIntegral E U I (leviTransferSum E U d) = weightedFamilySum E U I d := by
  let T := leviTransferSum E U
  let S := weightedFamilySum E U I
  let s := (T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict).choose
  have hs : T.rangeRestrict.comp s = LinearMap.id :=
    (T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict).choose_spec
  have he : (endoscopicIntegral E U I).comp (LinearMap.range T).subtype = S.comp s :=
    (S.comp s).exists_extend.choose_spec
  have ht : T (s (T.rangeRestrict d)) = T d :=
    congrArg Subtype.val (LinearMap.congr_fun hs (T.rangeRestrict d))
  have hz : s (T.rangeRestrict d) - d ∈ LinearMap.ker T := by
    rw [LinearMap.mem_ker, map_sub, ht, sub_self]
  have hv : S (s (T.rangeRestrict d)) = S d :=
    sub_eq_zero.mp ((map_sub S _ _).symm.trans (LinearMap.mem_ker.mp (hk hz)))
  exact (LinearMap.congr_fun he (T.rangeRestrict d)).trans hv

theorem weightedQuotientLaws : WeightedQuotientLaws := by
  intro A B W _ _ ι _ E U N κ R hker I J hN hind hact T S G
  have hk : LinearMap.ker T ≤ LinearMap.ker S := by
    refine hker.trans (Submodule.span_le.mpr ?_)
    rintro d (⟨i, δ, hδ, rfl⟩ | ⟨r, j, x, hx, δ, rfl⟩ | ⟨r, j, k, δ, _, rfl⟩)
    · rw [SetLike.mem_coe, LinearMap.mem_ker, weightedFamilySum_single]
      exact hN i δ hδ
    · rw [SetLike.mem_coe, LinearMap.mem_ker, weightedFamilySum_single, hind,
        map_sub, hact r x hx, sub_self]
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, weightedFamilySum_single,
        weightedFamilySum_single, hind, hind, sub_self]
  have he : ∀ d, G (T d) = S d := endoscopicIntegral_transfer E U I hk
  refine ⟨hk, he, ?_, ?_⟩
  · intro d d' hd
    rw [← he, ← he, hd]
  · intro G' hG' γ hγ
    obtain ⟨d, rfl⟩ := hγ
    exact (hG' d).trans (he d).symm

end Langlands.Stabilization.Local.Weighted

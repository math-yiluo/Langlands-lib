import Langlands.Stabilization.Local.Weighted.EndoscopicInductionStatement
import Langlands.Stabilization.Local.Weighted.WeightedQuotientProof

/-! # Induction for a sum of transfers -/

open Classical Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm

namespace Langlands.Stabilization.Local.Weighted

universe u v

/-- The weighted sum of a family is the sum of its individual weighted terms. -/
theorem weightedFamilySum_apply {R G : Tests.{u,v}} {W : Type*} [Group W] [TopologicalSpace W]
    {ι : Type*} [Fintype ι] (E : ι → WeightedTransfer R W)
    (U : ∀ i, Submodule ℂ (Dist (E i).target)) (J : ∀ i, Dist (E i).target →ₗ[ℂ] Dist G)
    (b : ∀ i, U i) : weightedFamilySum E U J b = ∑ i, J i (b i) := by
  rw [weightedFamilySum, LinearMap.sum_apply]
  rfl

/-- MW II.1.15(1): the induction of a distribution in the transfer image lies in
the transfer image, and the descended endoscopic integral is compatible with
induction. -/
theorem endoscopicInductionLaws : EndoscopicInductionLaws := by
  intro R M G W _ _ ι _ κ _ Λ _ L E D U V A _ _ _ aG aR aM aL c f j c' I J d
    hM hR hV hcomm hind γ hγ
  obtain ⟨b, rfl⟩ := hγ
  let t := fun i => (⟨(c' i).dualMap (b i), hV i _ (b i).property⟩ : V (j i))
  let y : ∀ k, V k := ∑ i, Pi.single (j i) (t i)
  have hy : leviTransferSum D V y = c.dualMap (leviTransferSum E U b) := by
    dsimp only [y]
    unfold leviTransferSum
    conv_rhs => rw [weightedFamilySum_apply, map_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [weightedFamilySum_single]
    apply LinearMap.ext
    intro x
    exact congrArg (b i).val (hcomm i x).symm
  refine ⟨⟨y, hy⟩, ?_⟩
  rw [← hy, endoscopicIntegral_transfer D V I hM]
  have step (i : ι) : I (j i) (t i) = ∑ l, d l • (f l).dualMap (J l i (b i)) :=
    hind i _ (b i).property
  simp only [y, map_sum, weightedFamilySum_single, step]
  simp only [endoscopicIntegral_transfer E U _ (hR _), weightedFamilySum_apply,
    map_sum, Finset.smul_sum]
  exact Finset.sum_comm

end Langlands.Stabilization.Local.Weighted

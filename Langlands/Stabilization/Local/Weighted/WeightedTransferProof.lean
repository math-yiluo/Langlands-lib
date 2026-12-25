import Langlands.Stabilization.Local.Weighted.WeightedTransferStatement
import Langlands.Stabilization.Local.Weighted.GermsProof

/-! # Weighted expansions under transfer and stable subtraction -/

open Filter Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm

universe u v w x y z

namespace Langlands.Stabilization.Local.Weighted

variable {A B : Tests.{u,v}} {W : Type w} [Group W] [TopologicalSpace W]
  {ι : Type x} [Fintype ι] (E : ι → WeightedTransfer B W) {F : Filter (Dist A)}

/-- Transferred sums of representatives that agree near the source agree there. -/
theorem endoscopicWeighted_congr (m : ℕ)
    {h h' : ∀ i, Dist A →ₗ[ℂ] Dist (E i).target} (he : ∀ i, h i =ᶠ[F] h' i) :
    endoscopicWeighted E m h =ᶠ[F] endoscopicWeighted E m h' := by
  have hh : ∀ᶠ δ in F, ∀ i, h i δ = h' i δ := eventually_all.mpr he
  filter_upwards [hh] with δ hδ
  simp only [endoscopicWeighted, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, hδ]

/-- Transferred sums of representatives that vanish near the source vanish there. -/
theorem endoscopicWeighted_vanish (m : ℕ)
    {h : ∀ i, Dist A →ₗ[ℂ] Dist (E i).target} (he : ∀ i, ∀ᶠ δ in F, h i δ = 0) :
    ∀ᶠ δ in F, endoscopicWeighted E m h δ = 0 := by
  filter_upwards [eventually_all.mpr he] with δ hδ
  simp only [endoscopicWeighted, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, hδ, map_zero, smul_zero, Finset.sum_const_zero]

/-- The transfer and subtraction steps of MW II.2.4–6 for weighted expansions. -/
theorem weightedTransferLaws : WeightedTransferLaws.{u, v, w, x, y, z} := by
  intro A B W _ _ ι _ E F Y _ p C hC Z _ q U hU hrows hdet S R h hExp
  have hex (m : ℕ) : WeightedExpansion A B F p C (endoscopicWeighted E m S)
      (endoscopicWeighted E m R) (endoscopicWeighted E m h) := by
    constructor
    · rintro _ ⟨δ, rfl⟩
      rw [← geometricAt_regularNear B p C hC, endoscopicWeighted, LinearMap.sum_apply]
      apply Submodule.sum_mem
      intro i _
      rw [LinearMap.smul_apply]
      apply Submodule.smul_mem
      apply (Submodule.mem_dualAnnihilator _).mpr
      intro f hf
      have hs := (hExp i).1 (LinearMap.mem_range_self (h i) δ)
      rw [← geometricAt_regularNear (E i).target (q i) (U i) (hU i)] at hs
      exact (Submodule.mem_dualAnnihilator _).mp hs _
        ((hrows i).transfer_vanishing (E i).isTransfer (hdet i) hf)
    · intro f
      filter_upwards [eventually_all.mpr fun i => (hExp i).2 ((E i).transfer f)] with δ hδ
      simp only [endoscopicWeighted, LinearMap.sum_apply, LinearMap.smul_apply,
        LinearMap.comp_apply, LinearMap.dualMap_apply, hδ, smul_add, Finset.sum_add_distrib]
  refine ⟨hex, fun h' he m => Germ.coe_eq.mpr (endoscopicWeighted_congr E m he), ?_⟩
  intro I P g hg
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨δ, rfl⟩
    exact (supportedOn B p C).sub_mem (hg.1 (LinearMap.mem_range_self g δ))
      ((hex 1).1 (LinearMap.mem_range_self _ δ))
  · intro f
    filter_upwards [hg.2 f, (hex 1).2 f] with δ hI hS
    simp only [stableWeighted, LinearMap.sub_apply, hI, hS]
    abel
  · intro g' h' eg eh
    apply Germ.coe_eq.mpr
    filter_upwards [eg, endoscopicWeighted_congr E 1 eh] with δ e₁ e₂
    simp only [stableWeighted, LinearMap.sub_apply, e₁, e₂]
  · intro eg eh
    refine ⟨?_, fun m => Germ.coe_eq.mpr (endoscopicWeighted_vanish E m eh)⟩
    apply Germ.coe_eq.mpr
    filter_upwards [eg, endoscopicWeighted_vanish E 1 eh] with δ e₁ e₂
    simp only [stableWeighted, LinearMap.sub_apply, e₁, e₂, sub_zero]

end Langlands.Stabilization.Local.Weighted

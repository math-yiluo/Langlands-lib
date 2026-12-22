import Langlands.Stabilization.Local.Weighted.WeightedQuotient

/-! # Independence of the endoscopic integral from a decomposition -/

open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm

universe u v w x y z

namespace Langlands.Stabilization.Local.Weighted

/-- The kernel argument of MW II.1.15 under the transfer presentation of I.5.7
and the individual descent and invariance hypotheses of II.1.13–14. -/
def WeightedQuotientLaws : Prop :=
  ∀ (A B : Tests.{u,v}) (W : Type w) [Group W] [TopologicalSpace W]
    (ι : Type x) [Fintype ι] (E : ι → WeightedTransfer A W)
    (U : ∀ i, Submodule ℂ (Dist (E i).target)) (N : ∀ i, Submodule ℂ (U i))
    (κ : Type z) (R : κ → RelevantInductions.{u,v,w,x,y} E U),
    LinearMap.ker (leviTransferSum E U) ≤ Submodule.span ℂ (weightedRelations E U N R) →
    ∀ (I : ∀ i, Dist (E i).target →ₗ[ℂ] Dist B) (J : ∀ r, (R r).space →ₗ[ℂ] Dist B),
      (∀ i, ∀ δ ∈ N i, I i δ = 0) →
      (∀ r j δ, I ((R r).target j) ((R r).induce j δ) = J r δ) →
      (∀ r, ∀ x ∈ (R r).automorphisms, ∀ δ, J r (x δ) = J r δ) →
      let T := leviTransferSum E U
      let S := weightedFamilySum E U I
      let G := endoscopicIntegral E U I
      LinearMap.ker T ≤ LinearMap.ker S ∧
      (∀ d, G (T d) = S d) ∧
      (∀ d d', T d = T d' → S d = S d') ∧
      (∀ G' : Dist A →ₗ[ℂ] Dist B, (∀ d, G' (T d) = S d) →
        ∀ γ ∈ LinearMap.range T, G' γ = G γ)

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.WeightedQuotientLaws

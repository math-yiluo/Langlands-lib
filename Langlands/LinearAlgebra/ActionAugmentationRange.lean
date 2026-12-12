import Langlands.LinearAlgebra.AugmentationSubmoduleRank
import Langlands.LinearAlgebra.InvariantFormAugmentation

/-!
# Augmentation from a single operator
-/

namespace Langlands.LinearAlgebra

open Module

universe u v w

/-- For a finite-dimensional action with a right-nondegenerate invariant form,
an element with the common fixed space has the full augmentation as the image
of its action minus identity. -/
def ActionAugmentationRangeStatement : Prop :=
  ∀ (K : Type u) (M : Type v) (G : Type w) [Field K] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] [Group G] (ρ : G →* (M ≃ₗ[K] M))
    (β : M →ₗ[K] M →ₗ[K] K) (_ : ∀ g x y, β (ρ g x) (ρ g y) = β x y)
    (_ : ∀ y, (∀ x, β x y = 0) → y = 0)
    (g : G) (_ : ∀ x : M, ρ g x = x ↔ ∀ h : G, ρ h x = x),
      LinearMap.range ((ρ g).toLinearMap - 1) = actionAugmentationSubmodule ρ

/-- Rank-nullity and the dimension formula for the augmentation give equality
from the inclusion of the single-operator image in the augmentation. -/
theorem actionAugmentationRange : ActionAugmentationRangeStatement.{u, v, w} := by
  intro K M G _ _ _ _ _ ρ β hβ hnd g hg
  let d := (ρ g).toLinearMap - 1
  have hker : LinearMap.ker d = actionFixedSubmodule ρ := by
    ext x
    change x ∈ LinearMap.ker ((ρ g).toLinearMap - 1) ↔ x ∈ actionFixedSubmodule ρ
    rw [actionFixedSubmodule, LinearMap.mem_ker, Submodule.mem_iInf,
      LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
    constructor
    · intro hx h
      exact sub_eq_zero.mpr ((hg x).mp hx h)
    · intro hx
      exact (hg x).mpr fun h => sub_eq_zero.mp (hx h)
  have hdim := finrank_augmentation_add_finrank_fixed ρ β hβ hnd
  have hd := LinearMap.finrank_range_add_finrank_ker d
  rw [hker] at hd
  apply Submodule.eq_of_le_of_finrank_eq (le_iSup (fun h => LinearMap.range ((ρ h).toLinearMap - 1)) g)
  change finrank K (LinearMap.range d) = finrank K (actionAugmentationSubmodule ρ)
  exact Nat.add_right_cancel (hd.trans hdim.symm)

end Langlands.LinearAlgebra

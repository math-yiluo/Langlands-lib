import Langlands.Stabilization.Local.Weighted.WeightedGerm
import Langlands.Stabilization.Local.Weighted.StableGerm

/-! # Recovery at the center from nearby weighted germs -/

open Filter Topology Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm

universe u v w

namespace Langlands.Stabilization.Local.Weighted

variable (A : Tests.{u,v}) {Y : Type w} [TopologicalSpace Y] (p : A.Index → Y)
  (C : Set Y) (D : Set (Dist A))

/-- Restriction to the set `D` used to compare weighted germs in MW II.2.8–9. -/
def nearIn : Filter (Dist A) := nearClasses A p C ⊓ 𝓟 D

/-- Every distribution in `H` has arbitrarily close lifts inside `D`. -/
def HasGermLifts (H : Submodule ℂ (Dist A)) (u₀ : Dist A →ₗ[ℂ] Dist A) : Prop :=
  ∀ S ∈ nearClasses A p C, ∀ τ ∈ H, ∃ γ ∈ D, γ ∈ S ∧ u₀ γ = τ

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.HasGermLifts

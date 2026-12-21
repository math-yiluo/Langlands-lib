import Langlands.Stabilization.Local.Weighted.StableGerm

/-! # Stability and lifting for the ordinary Shalika germ -/

open Filter Topology Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm

universe u v w

namespace Langlands.Stabilization.Local.Weighted

/-- MW II.2.2, for the ordinary germ and stable rows on the invariant test quotient. -/
def StableGermLaws : Prop :=
  ∀ (A : Tests.{u,v}) [TopologicalSpace A.Index] (s : A.Index → A.Index →₀ ℂ)
    (Y : Type w) [TopologicalSpace Y] (p : A.Index → Y) (C : Set Y),
    C.Finite → Continuous p → (∀ f : A.Q, Continuous fun i => stableRow A s i f) →
    StableCutoffs A s p C →
    ∀ [FiniteDimensional ℂ (LocalTests A (regularNear A p C))]
      (g : Dist A →ₗ[ℂ] Dist A), ShalikaRepresentative A p C g →
      let D := supportedOn A p C ⊓ stableDual A s
      (∀ᶠ δ in nearClasses A p C, δ ∈ stableDual A s → g δ ∈ D) ∧
      ∀ V : Set A.Index, IsOpen V → Dense V → (∀ i ∈ V, ∀ j ∈ (s i).support, j ∈ V) →
        ∀ S ∈ nearClasses A p C, ∀ τ ∈ D,
          ∃ δ ∈ stableSpan A s V, δ ∈ regularSpan A V ∧ δ ∈ stableDual A s ∧ δ ∈ S ∧ g δ = τ

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.StableGermLaws

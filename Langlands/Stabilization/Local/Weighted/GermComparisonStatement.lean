import Langlands.Stabilization.Local.Weighted.GermComparison

/-! # Comparison, stability and the equisingular consequences of germ vanishing -/

open Filter Topology Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm

universe u v w x

namespace Langlands.Stabilization.Local.Weighted

/-- The two reductions in MW II.2.8–9 and their vanishing cases in II.2.10.
`P` and `P'` collect the terms strictly between the two extreme Levi spaces. -/
def GermComparisonLaws : Prop :=
  ∀ (A B : Tests.{u,v}) (Y : Type w) [TopologicalSpace Y] (p : A.Index → Y)
    (C : Set Y) (Z : Type x) [TopologicalSpace Z] (q : B.Index → Z) (U : Set Z),
    C.Finite → U.Finite →
    ∀ [FiniteDimensional ℂ (LocalTests B (regularNear B q U))]
      (D : Set (Dist A)) (u₀ : Dist A →ₗ[ℂ] Dist A), ShalikaRepresentative A p C u₀ →
      let F := nearIn A p C D
      ∀ (I P g : Dist A →ₗ[ℂ] Dist B),
        WeightedExpansion A B F q U I (I.comp u₀ + P) g →
        (∀ (I' P' g' : Dist A →ₗ[ℂ] Dist B),
          WeightedExpansion A B F q U I' (I'.comp u₀ + P') g' →
          P =ᶠ[F] P' → HasGermLifts A p C D (supportedOn A p C) u₀ →
          (∀ γ ∈ D, I γ = I' γ) →
          let atCenter := ∀ τ ∈ supportedOn A p C, I τ = I' τ
          (atCenter ↔ g =ᶠ[F] g') ∧
          ((∀ᶠ γ in F, g γ = 0) → (∀ᶠ γ in F, g' γ = 0) → atCenter)) ∧
        ∀ [FiniteDimensional ℂ (LocalTests A (regularNear A p C))]
          (s : A.Index → A.Index →₀ ℂ) (t : B.Index → B.Index →₀ ℂ),
          D ⊆ stableDual A s → (∀ᶠ δ in F, P δ ∈ stableDual B t) →
          HasGermLifts A p C D (supportedOn A p C ⊓ stableDual A s) u₀ →
          (∀ δ ∈ D, I δ ∈ stableDual B t) →
          let atCenter := ∀ τ ∈ supportedOn A p C ⊓ stableDual A s, I τ ∈ stableDual B t
          (atCenter ↔ ∀ᶠ δ in F, g δ ∈ stableDual B t) ∧
          ((∀ᶠ δ in F, g δ = 0) → atCenter)

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.GermComparisonLaws

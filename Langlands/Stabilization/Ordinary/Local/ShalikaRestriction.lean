import Langlands.Stabilization.Local.Weighted.StableGerm

/-! # Restriction of the ordinary Shalika germ to smaller sets of classes -/

open Filter Topology Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Stabilization.Local.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm

set_option autoImplicit false
universe u v w

namespace Langlands.Stabilization.Ordinary.Local

/-- The representative at a larger set agrees with any representative at a
smaller set on an entire neighborhood subspace. With stable cutoffs this
also holds for both regular row families in a common neighborhood. -/
def ShalikaRestrictionStatement : Prop :=
  ∀ (A : Tests.{u,v}) (Y : Type w) [TopologicalSpace Y] (p : A.Index → Y)
    (C D : Set Y), D ⊆ C → ∀ [FiniteDimensional ℂ (LocalTests A (regularNear A p C))]
    (g h : Dist A →ₗ[ℂ] Dist A), ShalikaRepresentative A p C g →
    ShalikaRepresentative A p D h →
    let L := geometricAt A (regularNear A p D)
    FiniteDimensional ℂ (LocalTests A (regularNear A p D)) ∧
    (∀ δ ∈ supportedOn A p D, g δ = δ) ∧
    (g : Dist A → Dist A) =ᶠ[nearClasses A p D] h ∧
    ∀ (s : A.Index → A.Index →₀ ℂ), StableCutoffs A s p D →
      ∃ U ∈ 𝓝ˢ D,
        (∀ δ ∈ supportedOn A p U, g δ = h δ ∧ g δ ∈ L ∧
          (δ ∈ stableDual A s → g δ ∈ stableDual A s)) ∧
        ∀ i, p i ∈ U → g (A.eval i) = h (A.eval i) ∧
          g (stableRow A s i) = h (stableRow A s i) ∧
          g (stableRow A s i) ∈ L ⊓ stableDual A s

end Langlands.Stabilization.Ordinary.Local

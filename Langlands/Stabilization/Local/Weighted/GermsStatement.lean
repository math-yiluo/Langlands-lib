import Langlands.Stabilization.Local.Weighted.Germs

/-! # Existence, uniqueness and lifting for ordinary distribution germs -/

open Filter Topology Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm

universe u v w

namespace Langlands.Stabilization.Local.Weighted

/-- MW II.2.1 and the finite union in II.2.2 in the orbital test quotient.
The detecting locus plays the role of the dense open set of regular elements. -/
def OrdinaryShalikaLaws : Prop :=
  ∀ (A : Tests.{u,v}) (Y : Type w) [TopologicalSpace Y] (p : A.Index → Y)
    (C : Set Y), C.Finite →
    let L := regularNear A p C
    let N := nearClasses A p C
    geometricAt A L = supportedOn A p C ∧
    (∀ S : Set (Dist A), S ∈ N ↔ ∃ U ∈ 𝓝ˢ C, (supportedOn A p U : Set (Dist A)) ⊆ S) ∧
    ShalikaRepresentative A p C (shalikaProjection A p C) ∧
    ∀ [FiniteDimensional ℂ (LocalTests A L)],
      (∀ G : LinearGerm A p C (Dist A), IsOrdinaryShalika A p C G ↔ G = ordinaryShalika A p C) ∧
      ∀ (g : Dist A →ₗ[ℂ] Dist A), ShalikaRepresentative A p C g →
        IsGerm A L g ∧ ∀ V, Detects A L V → ∀ S ∈ N, ∀ U ∈ L,
          ∀ τ ∈ supportedOn A p C, ∃ γ ∈ regularSpan A (U ∩ V), γ ∈ S ∧ g γ = τ

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.OrdinaryShalikaLaws

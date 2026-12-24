import Langlands.Stabilization.Ordinary.Local.OrbitPatch

/-! # From a relative neighbourhood to the entire orbit -/

open Langlands.Global Langlands.Endoscopy.Global Langlands.Stabilization.Geometric
open scoped CategoryTheory.MonObj

set_option autoImplicit false
universe u

namespace Langlands.Stabilization.Ordinary.Local

attribute [local instance] Component.pointTopology

/-- Within a closed invariant set, a compact subgroup patch around its base point
makes the whole orbit open and bounds the invariant image there by one line. -/
def OpenOrbitImageStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : FinitePlace F)
    (H : LocalTestData (Sum.inr v : Place F)) (i : H.I) [IsTopologicalGroup (H.C i).points]
    [T2Space (H.C i).points] [LocallyCompactSpace (H.C i).points]
    [TotallyDisconnectedSpace (H.C i).points]
    (X : Set (H.C i).points), IsClosed X →
    (∀ z, ∀ a ∈ X, H.embed i z * a ∈ X) → (∀ y, ∀ a ∈ X, y⁻¹ * a * y ∈ X) →
    ∀ (x : (H.C i).points), x ∈ X →
    ∀ K : Subgroup (H.C i).points, IsCompact (K : Set (H.C i).points) →
    (∃ U, IsOpen U ∧ x ∈ U ∧ U ∩ X ⊆ orbitPatchSet (H := H) i K x) →
    let O := orbitPatchSet (H := H) i ⊤ x
    IsClosed (X \ O) ∧
      ∀ (V : Type u) [AddCommGroup V] [Module ℂ V] (q : H.componentTests i →ₗ[ℂ] V),
        (∀ y f, q (conjugateTest (H := H) i y f) = q f) →
        (∀ f : H.componentTests i, (∀ a ∈ X, f.val a = 0) → q f = 0) →
        ∃ w : V, ∀ f : H.componentTests i, (∀ a ∈ X \ O, f.val a = 0) →
          ∃ c : ℂ, q f = c • w

end Langlands.Stabilization.Ordinary.Local

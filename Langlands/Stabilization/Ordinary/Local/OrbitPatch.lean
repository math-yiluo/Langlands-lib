import Langlands.Stabilization.Ordinary.Local.CompactConjugation

/-! # Invariant images of tests on a compact subgroup orbit modulo the centre -/

open Langlands.Global Langlands.Endoscopy.Global Langlands.Stabilization.Geometric
open scoped CategoryTheory.MonObj

set_option autoImplicit false
universe u

namespace Langlands.Stabilization.Ordinary.Local

attribute [local instance] Component.pointTopology

/-- The conjugacy orbit under `K` saturated by the given central translations. -/
def orbitPatchSet {F : Type} [Field F] [NumberField F] {v : FinitePlace F}
    {H : LocalTestData (Sum.inr v : Place F)} (i : H.I) (K : Subgroup (H.C i).points)
    (x : (H.C i).points) : Set (H.C i).points :=
  {a | ∃ z : H.Z, ∃ k ∈ K, a = H.embed i z * (k⁻¹ * x * k)}

/-- If an invariant linear map depends only on restriction to `X`, tests supported
on a single compact subgroup orbit modulo the centre within `X` have image of
dimension at most one. -/
def OrbitPatchStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : FinitePlace F)
    (H : LocalTestData (Sum.inr v : Place F)) (i : H.I) [IsTopologicalGroup (H.C i).points]
    (K : Subgroup (H.C i).points), IsCompact (K : Set (H.C i).points) →
    ∀ (X : Set (H.C i).points), (∀ k ∈ K, ∀ a ∈ X, k⁻¹ * a * k ∈ X) →
    ∀ (x : (H.C i).points) (V : Type u) [AddCommGroup V] [Module ℂ V]
      (q : H.componentTests i →ₗ[ℂ] V),
      (∀ k ∈ K, ∀ f, q (conjugateTest (H := H) i k f) = q f) →
      (∀ f : H.componentTests i, (∀ a ∈ X, f.val a = 0) → q f = 0) →
      ∃ w : V, ∀ f : H.componentTests i,
        (∀ a ∈ X, a ∉ orbitPatchSet (H := H) i K x → f.val a = 0) →
        ∃ c : ℂ, q f = c • w

end Langlands.Stabilization.Ordinary.Local

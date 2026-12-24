import Langlands.Stabilization.Ordinary.Local.BaireOrbitPatch
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # The dimension bound for an invariant image on finitely many orbits -/

open Langlands.Global Langlands.Endoscopy.Global Langlands.Stabilization.Geometric
open scoped CategoryTheory.MonObj

set_option autoImplicit false
universe u

namespace Langlands.Stabilization.Ordinary.Local

attribute [local instance] Component.pointTopology

/-- The invariant image of finite-place component tests depending only on a
closed invariant set covered by finitely many conjugacy classes modulo central
translations has dimension bounded by the number of representatives. -/
def FiniteOrbitImageStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : FinitePlace F)
    (H : LocalTestData (Sum.inr v : Place F)) (i : H.I) [IsTopologicalGroup (H.C i).points]
    [T2Space (H.C i).points] [LocallyCompactSpace (H.C i).points]
    [TotallyDisconnectedSpace (H.C i).points] [SigmaCompactSpace (H.C i).points],
    IsSigmaCompact (Set.range (H.embed i)) →
    ∀ (R : Finset (H.C i).points) (X : Set (H.C i).points), IsClosed X →
    (∀ z, ∀ a ∈ X, H.embed i z * a ∈ X) → (∀ y, ∀ a ∈ X, y⁻¹ * a * y ∈ X) →
    (∀ a ∈ X, ∃ r ∈ R, a ∈ orbitPatchSet (H := H) i ⊤ r) →
    ∀ (V : Type u) [AddCommGroup V] [Module ℂ V] (q : H.componentTests i →ₗ[ℂ] V),
      (∀ y f, q (conjugateTest (H := H) i y f) = q f) →
      (∀ f : H.componentTests i, (∀ a ∈ X, f.val a = 0) → q f = 0) →
      FiniteDimensional ℂ (LinearMap.range q) ∧ Module.finrank ℂ (LinearMap.range q) ≤ R.card

end Langlands.Stabilization.Ordinary.Local

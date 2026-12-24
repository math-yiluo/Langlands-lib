import Langlands.Stabilization.Ordinary.Local.OrbitPatch
import Mathlib.Topology.Compactness.SigmaCompact

/-! # Finding a relatively open compact subgroup patch -/

open Langlands.Global Langlands.Endoscopy.Global Langlands.Stabilization.Geometric
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

attribute [local instance] Component.pointTopology

/-- A nonempty closed set covered by countably many conjugacy classes modulo the
central image contains a point with a relatively open compact subgroup patch. -/
def BaireOrbitPatchStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : FinitePlace F)
    (H : LocalTestData (Sum.inr v : Place F)) (i : H.I) [IsTopologicalGroup (H.C i).points]
    [T2Space (H.C i).points] [LocallyCompactSpace (H.C i).points]
    [TotallyDisconnectedSpace (H.C i).points] [SigmaCompactSpace (H.C i).points],
    IsSigmaCompact (Set.range (H.embed i)) →
    ∀ (X : Set (H.C i).points), IsClosed X → X.Nonempty →
    ∀ (R : Set (H.C i).points), R.Countable →
    (∀ a ∈ X, ∃ r ∈ R, a ∈ orbitPatchSet (H := H) i ⊤ r) →
    ∃ x ∈ X, ∃ K : Subgroup (H.C i).points, IsCompact (K : Set (H.C i).points) ∧
      IsOpen (K : Set (H.C i).points) ∧
      ∃ U, IsOpen U ∧ x ∈ U ∧ U ∩ X ⊆ orbitPatchSet (H := H) i K x

end Langlands.Stabilization.Ordinary.Local

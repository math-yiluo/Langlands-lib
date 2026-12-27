import Langlands.Endoscopy.Global.LocalOrbital

/-! # Prescribing local orbital integrals with a support restriction -/

open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Endoscopy.Global Langlands.Stabilization.Geometric

set_option autoImplicit false
universe u

namespace Langlands.Stabilization.Ordinary.Local

attribute [local instance] Component.pointTopology

/-- With trivial central subgroup at a finite place, normalized orbital integrals
at finitely many distinct rational classes on one component can be prescribed by
a test supported in any open set around the representatives. -/
def LocalOrbitalInterpolationStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : FinitePlace F)
    (H : LocalTestData (Sum.inr v : Place F)) [Subsingleton H.Z]
    (i : H.I) [T2Space (H.C i).points] [LocallyCompactSpace (H.C i).points]
    [TotallyDisconnectedSpace (H.C i).points] (m : H.Measures) (h : m.Converges)
    (J : Type u) [Finite J] (x : J → H.Reg i),
    (∀ a b (g : (H.C i).points), g⁻¹ * (x a).val * g = (x b).val → a = b) →
    ∀ U : Set (H.C i).points, IsOpen U → (∀ a, (x a).val ∈ U) →
    ∀ b : J → ℂ, ∃ f : H.Test, (∀ j, j ≠ i → f j = 0) ∧
      (∀ y ∉ U, H.eval i y f = 0) ∧ ∀ a, m.normalized h ⟨i, x a⟩ f = b a

end Langlands.Stabilization.Ordinary.Local

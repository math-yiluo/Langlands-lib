import Langlands.Endoscopy.Global.LocalOrbital

/-! # Separating transfer rows above a local regular class -/

open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Endoscopy.Global Langlands.Stabilization.Geometric

set_option autoImplicit false
universe u z

namespace Langlands.Stabilization.Ordinary.Local

attribute [local instance] Component.pointTopology

/-- The relative transfer factor formula for distinct characters allows
simultaneous prescription of transfer values with an open support constraint. -/
def LocalFibreInterpolationStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : FinitePlace F)
    (H : LocalTestData (Sum.inr v : Place F)) [Subsingleton H.Z]
    (i : H.I) [T2Space (H.C i).points] [LocallyCompactSpace (H.C i).points]
    [TotallyDisconnectedSpace (H.C i).points] (m : H.Measures) (h : m.Converges)
    (D : Type u) [CommGroup D] [Fintype D] (x : D → H.Reg i),
    (∀ a b (g : (H.C i).points), g⁻¹ * (x a).val * g = (x b).val → a = b) →
    ∀ (K : Type z) (χ : K → D →* ℂ) (Δ : K → D → ℂ), Function.Injective χ →
    (∀ k, Δ k 1 ≠ 0) → (∀ k d, Δ k d = χ k d * Δ k 1) →
    ∀ U : Set (H.C i).points, IsOpen U → (∀ a, (x a).val ∈ U) →
    ∀ b : K → ℂ, ∃ f : H.Test, (∀ j, j ≠ i → f j = 0) ∧
      (∀ y ∉ U, H.eval i y f = 0) ∧
      ∀ k, ∑ d, Δ k d * m.normalized h ⟨i, x d⟩ f = b k

end Langlands.Stabilization.Ordinary.Local

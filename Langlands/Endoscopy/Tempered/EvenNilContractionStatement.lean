import Langlands.Endoscopy.Generic.EvenOrbit

/-! # Contraction of nilpotent elements in the even orthogonal Lie algebra -/

noncomputable section
namespace Langlands.Endoscopy.EvenOrthogonal
open Generic Filter
open scoped _root_.Topology

/-- A common compact open additive subgroup for adjoint contraction
and lifting inverse shifts to the tangent space. -/
def EvenNilContractionStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (m : ℕ) (d : Fˣ),
    let G := evenPoints m d
    let Y := lieSpace m d
    letI := evenAdjoint m d
    ∃ L : AddSubgroup Y, IsOpen (L : Set Y) ∧ IsCompact (L : Set Y) ∧
      ∀ p : Fˣ, Tendsto (fun h : ℕ => (p : F) ^ h) atTop (𝓝 0) →
        ∀ x : Y, x ∈ L → IsNilpotent x.val →
          ∃ g : G, p⁻¹ • g • x ∈ L ∧
            ∀ s : Y, s ∈ L → ∃ u y : Y, u - g⁻¹ • s ∈ L ∧
              u.val = y.val * x.val - x.val * y.val

end Langlands.Endoscopy.EvenOrthogonal

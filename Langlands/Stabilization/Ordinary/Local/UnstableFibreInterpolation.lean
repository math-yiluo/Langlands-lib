import Langlands.Endoscopy.Global.LocalOrbital
import Mathlib.Topology.InductiveDimension.Classes

/-! # Transfer interpolation in the kernel of stable orbital integrals -/

open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Endoscopy.Global Langlands.Stabilization.Geometric

set_option autoImplicit false
universe u z r

namespace Langlands.Stabilization.Ordinary.Local

attribute [local instance] Component.pointTopology

/-- Under local constancy of stable orbital values at the chosen parameter,
the nontrivial character rows can be prescribed on unstable tests. -/
def UnstableFibreInterpolationStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : FinitePlace F)
    (H : LocalTestData (Sum.inr v : Place F)) [Subsingleton H.Z]
    (i : H.I) [T2Space (H.C i).points] [LocallyCompactSpace (H.C i).points]
    [TotallyDisconnectedSpace (H.C i).points] (m : H.Measures) (h : m.Converges)
    (R : ∀ j (s : H.Reg j), H.Representatives j s) (t : H.Reg i)
    (D : Type u) [CommGroup D] [Fintype D] (x : D ≃ ↥(R i t).reps),
    (∀ d, H.weight i (x d).val = H.weight i t) →
    ∀ (Y : Type r) [TopologicalSpace Y] [ZeroDimensionalSpace Y]
      (P : (H.C i).points → Y), Continuous P →
    (∀ g y, P (g⁻¹ * y * g) = P y) →
    (∀ s : H.Reg i, ∀ y ∈ (R i s).reps, P y.val = P s.val) →
    (∀ f : H.Test, ∃ W : Set Y, IsOpen W ∧ P t.val ∈ W ∧
      ∀ s : H.Reg i, P s.val ∈ W → m.stable h (R i s) f = m.stable h (R i t) f) →
    ∀ (K : Type z) (χ : K → D →* ℂ) (Δ : K → D → ℂ), Function.Injective χ →
    (∀ k, Δ k 1 ≠ 0) → (∀ k d, Δ k d = χ k d * Δ k 1) →
    ∀ k₀, χ k₀ = 1 →
    ∀ U : Set (H.C i).points, IsOpen U → (∀ a, (x a).val.val ∈ U) →
    ∀ b : K → ℂ, b k₀ = 0 →
    ∃ f : H.Test, (∀ j, j ≠ i → f j = 0) ∧ (∀ y ∉ U, H.eval i y f = 0) ∧
      (∀ k, ∑ d, Δ k d * m.normalized h ⟨i, (x d).val⟩ f = b k) ∧
      ∀ j (s : H.Reg j), m.stable h (R j s) f = 0

end Langlands.Stabilization.Ordinary.Local

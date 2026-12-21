import Mathlib.Analysis.Complex.Basic
import Mathlib.Order.Preorder.Finite
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Maximal weights in the orbit sums of Arthur §3.5 -/

namespace Langlands.Stabilization.Global

open scoped ComplexOrder

universe u v w x y

/-- Finite comparison in (3.5.8) and (3.5.11). Each `i` in the block `B` selects the
orbit of its leading triple. `terms i` indexes that orbit sum, with repetitions of
`source t` allowed. The coefficients on a localization fibre add before the comparison.
Only the equations at the leading orbits are needed. -/
def LeadingOrbitSumsStatement : Prop :=
  ∀ {X : Type u} {I : Type v} {T : Type w} {V : Type x} [Fintype V]
    {R : Type y} [PartialOrder R]
    (B : Finset I) (fibre : I → Finset X) (c : X → ℝ)
    (terms : I → Finset T) (source : T → I) (weight : I → V → R)
    (n : T → V → ℂ) (γ : T → ℝ),
    (∀ i ∈ B, ∀ a ∈ fibre i, 0 ≤ c a) →
    (∀ i ∈ B, ∀ t ∈ terms i, source t ∈ B ∧ 0 < γ t) →
    (∀ i ∈ B, ∃ t ∈ terms i, source t = i ∧ ∀ v, n t v ≠ 0) →
    (∀ i ∈ B, ∀ t ∈ terms i, ∀ v, n t v ≠ 0 →
      weight i v ≤ weight (source t) v ∧
      (weight i v = weight (source t) v → 0 < n t v)) →
    (∀ i ∈ B, ∑ t ∈ terms i,
      ((∑ a ∈ fibre (source t), c a : ℝ) : ℂ) * (∏ v, n t v) * γ t = 0) →
    ∀ i ∈ B, ∀ a ∈ fibre i, c a = 0

end Langlands.Stabilization.Global

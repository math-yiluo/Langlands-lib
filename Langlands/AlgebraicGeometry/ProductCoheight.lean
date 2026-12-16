import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-! # Pointwise codimension in flat families and products over a field -/

open AlgebraicGeometry CategoryTheory Order

universe u

namespace Langlands.AlgebraicGeometry

/-- Codimension on a flat family bounds the sum of the codimension on the base and the
codimension in the fibre. On a product over a field this gives the lower bound by the
sum at both projections, including at points with nontrivial residue field extensions. -/
def ProductCoheightStatement : Prop :=
  (∀ (X Y : Scheme.{u}) (p : X ⟶ Y) [Flat p] (x : X),
    coheight (p x) + coheight (p.asFiber x) ≤ coheight x) ∧
  ∀ (K : Type u) [Field K] (P X Y : Scheme.{u})
    (f : P ⟶ X) (g : P ⟶ Y) (s : X ⟶ Spec (.of K)) (t : Y ⟶ Spec (.of K)),
    IsPullback f g s t → ∀ z : P, coheight (f z) + coheight (g z) ≤ coheight z

end Langlands.AlgebraicGeometry

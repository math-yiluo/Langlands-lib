import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.Morphisms.Integral
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Noetherian

/-! # Codimension under projection of fibrewise incidence conditions -/

open AlgebraicGeometry CategoryTheory Order
open scoped ENat

universe u

namespace Langlands.AlgebraicGeometry

/-- Integral maps, for instance algebraic extensions of the ground field, do not
lower the coheight of the image point relative to the source point. -/
def IntegralCoheightStatement : Prop :=
  ∀ (X Y : Scheme.{u}) (g : X ⟶ Y) [IsIntegralHom g] (x : X), coheight x ≤ coheight (g x)

/-- Let `Z` map to the parameter space `A` and the configuration space `C`.
An incidence condition is tested by a flat evaluation `e` on a scheme integral over
a fibre over `C`. Projection to `A` loses at most the relative dimension `n`. -/
def IncidenceProjectionStatement : Prop :=
  ∀ (A Z C : Scheme.{u}) [IsLocallyNoetherian A] (n : ℕ) (p : Z ⟶ A)
    [SmoothOfRelativeDimension n p] (q : Z ⟶ C) (c : C)
    (T J : Scheme.{u}) (g : T ⟶ q.fiber c) [IsIntegralHom g] (e : T ⟶ J) [Flat e]
    (x : T),
    let z := q.fiberι c (g x)
    coheight (e x) ≤ coheight z ∧
    coheight z ≤ coheight (p z) + (n : ℕ∞) ∧
    ∀ d : ℕ, (d : ℕ∞) + n ≤ coheight (e x) → (d : ℕ∞) ≤ coheight (p z)

end Langlands.AlgebraicGeometry

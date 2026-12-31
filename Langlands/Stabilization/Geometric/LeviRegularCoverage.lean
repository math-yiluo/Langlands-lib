import Langlands.Stabilization.Geometric.LeviCosetDescent
import Langlands.Stabilization.Geometric.LeviRegularConjugacy

/-! # Rational orbits in the geometric class of a regular Levi image -/

noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open _root_.AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u
namespace Langlands.Stabilization.Geometric

/-- Each rational orbit in the ambient geometric class comes from a unique
rational orbit in the given geometric Levi class on this component. -/
def LeviRegularCoverageStatement : Prop :=
  LeviCosetDescentStatement.{u} → LeviRegularConjugacyStatement.{u} →
  ∀ {k : Type u} [Field k] [CharZero k] {L G : Component k} (m : L.G ⟶ G.G),
    IsLeviIn m → ∀ x : L.points, G.StronglyRegular (rationalPoints.map m x) →
    ∀ y : G.points, IsConj (toUnit (barSpec k) ≫ rationalPoints.map m x)
      (toUnit (barSpec k) ≫ y) → ∃ z : L.points,
      IsConj (toUnit (barSpec k) ≫ x) (toUnit (barSpec k) ≫ z) ∧
      IsConj (rationalPoints.map m z) y ∧
      ∀ z' : L.points, IsConj (toUnit (barSpec k) ≫ x) (toUnit (barSpec k) ≫ z') →
        IsConj (rationalPoints.map m z') y → IsConj z z'

end Langlands.Stabilization.Geometric

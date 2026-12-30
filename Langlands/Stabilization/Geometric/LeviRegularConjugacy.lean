import Langlands.Stabilization.Geometric.OrbitalClasses
import Langlands.Stabilization.Geometric.MultipleHom

/-! # Conjugators of stably conjugate Levi points with strongly regular image -/

noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open _root_.AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u
namespace Langlands.Stabilization.Geometric

/-- The full ambient centralizer lies in the Levi. If two Levi points
are geometrically conjugate there, every rational ambient conjugator
between their images comes from a unique rational Levi conjugator. -/
def LeviRegularConjugacyStatement : Prop :=
  ∀ {k : Type u} [Field k] [CharZero k] {L G : Component k} (m : L.G ⟶ G.G),
    IsLeviIn m → ∀ x : L.points, G.StronglyRegular (rationalPoints.map m x) →
    G.G.pointCentralizer (rationalPoints.map m x) ≤ SubgroupFunctor.range m ∧
    ∀ y : L.points, IsConj (toUnit (barSpec k) ≫ x) (toUnit (barSpec k) ≫ y) →
      ∀ g : G.points, MulAut.conj g (rationalPoints.map m x) = rationalPoints.map m y →
      ∃! l : L.points, rationalPoints.map m l = g ∧ MulAut.conj l x = y

end Langlands.Stabilization.Geometric

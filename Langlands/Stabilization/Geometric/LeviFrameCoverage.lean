import Langlands.Stabilization.Geometric.LeviRegularConjugacy
import Langlands.Stabilization.Geometric.LeviGaloisCoset

/-! # Rational lifts across components of a Levi embedding -/

noncomputable section
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u
namespace Langlands.Stabilization.Geometric

/-- On any component in the image of a Levi embedding, each rational point
geometrically conjugate to a strongly regular image comes from the same
geometric Levi class up to rational ambient conjugacy. -/
def LeviFrameCoverageStatement : Prop :=
  LeviCosetDescentStatement.{u} → LeviGaloisCosetStatement.{u} →
  LeviRegularConjugacyStatement.{u} →
  ∀ {k : Type u} [Field k] [CharZero k] {M G : MultipleGroup k}
    (m : LeviEmbedding M G) (i j : M.Index) (x : (M.component i).points),
    (G.component (m.index i)).StronglyRegular (rationalPoints.map (m.map i) x) →
    ∀ y : (G.component (m.index j)).points,
      G.GeometricallyConjugate (i := m.index i) (j := m.index j)
        (rationalPoints.map (m.map i) x) y →
      ∃ z : (M.component j).points, M.GeometricallyConjugate (i := i) (j := j) x z ∧
        IsConj (rationalPoints.map (m.map j) z) y

end Langlands.Stabilization.Geometric

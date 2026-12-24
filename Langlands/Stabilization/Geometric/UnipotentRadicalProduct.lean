import Langlands.Stabilization.Geometric.OrbitalClasses

/-! # Products with a normal unipotent subgroup -/

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric

/-- In particular, the translate of the radical by a unipotent element of a Levi
consists of unipotent elements of the ambient group. -/
def UnipotentRadicalProductStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] {C D : Component F}
    {P U : GroupScheme (Spec (CommRingCat.of F))}
    (l : C.G ⟶ P) (r : U ⟶ P) (p : P ⟶ D.G),
    IsUnipotent U → (SubgroupFunctor.range r).IsNormal →
    ∀ x : C.points, C.Unipotent x → ∀ y : rationalPoints U,
      D.Unipotent (rationalPoints.map (l ≫ p) x * rationalPoints.map (r ≫ p) y)

end Langlands.Stabilization.Geometric

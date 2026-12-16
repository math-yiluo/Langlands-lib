import Langlands.AlgebraicGeometry.AdicAffinePoints
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.LocalRing.Basic

/-! # The closed fibre detects isomorphisms between finite flat schemes -/

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace Langlands.AlgebraicGeometry

open AdicAffinePoints

/-- Detect isomorphisms between finite flat schemes over a Noetherian local ring
by testing the induced map on all points over the closed fibre. -/
def LocalFiniteFlatIsoStatement : Prop :=
  ∀ (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (X Y : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of R))
    (q : Y ⟶ Spec (CommRingCat.of R)) (g : Y ⟶ X), g ≫ p = q →
    IsFinite p → Flat p → IsFinite q → Flat q →
    (∀ (Z : Scheme.{u}) (b : Z ⟶ quotientSpec (maximalIdeal R) 0) (x : Z ⟶ X),
      x ≫ p = b ≫ quotientMap (maximalIdeal R) 0 →
      ∃! y : Z ⟶ Y, y ≫ g = x) → IsIso g

end Langlands.AlgebraicGeometry

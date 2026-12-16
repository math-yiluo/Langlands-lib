import Langlands.GroupScheme.Loop
import Langlands.GroupScheme.AffinePointFaithfullyFlatDescent
import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-! Faithfully flat descent in the coefficient algebra of a loop. -/

universe u

open AlgebraicGeometry CategoryTheory

namespace Langlands.GroupScheme.Loop

open AffinePointDescent

/-- A compatible positive loop or Laurent loop over a faithfully flat algebra
comes from a unique loop of the same kind over the original algebra. -/
def FaithfullyFlatDescentStatement : Prop :=
  ∀ {k : CommRingCat.{u}} (G : GroupScheme (Spec (CommRingCat.of (PowerSeries k))))
    [IsAffineHom G.X.hom] {A B : CommAlgCat.{u} k} (f : A ⟶ B),
    f.hom.toRingHom.FaithfullyFlat →
      (∀ x : (positive G).obj B,
        (positive G).map (inl f) x = (positive G).map (inr f) x →
          ∃! y : (positive G).obj A, (positive G).map f y = x) ∧
      (∀ x : (loop G).obj B,
        (loop G).map (inl f) x = (loop G).map (inr f) x →
          ∃! y : (loop G).obj A, (loop G).map f y = x)

end Langlands.GroupScheme.Loop

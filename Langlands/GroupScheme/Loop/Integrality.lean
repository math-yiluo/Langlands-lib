import Langlands.GroupScheme.Loop
import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-! Integrality on the punctured disc for an affine group scheme. -/

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme.Loop

/-- Positive loops embed into loops. Injective changes of coefficients reflect
integrality of a loop and induce injections on integral cosets. -/
def IntegralityStatement : Prop :=
  ∀ {k : CommRingCat.{u}} (G : GroupScheme (Spec (CommRingCat.of (PowerSeries k))))
    [IsAffineHom G.X.hom] (A : CommAlgCat.{u} k),
    Function.Injective ((inclusion G).app A) ∧
      ∀ {B : CommAlgCat.{u} k} (f : A ⟶ B), Function.Injective f.hom →
        (∀ g : (loop G).obj A, (loop G).map f g ∈ integral G B ↔ g ∈ integral G A) ∧
        Function.Injective (mapCosets G f)

end Langlands.GroupScheme.Loop

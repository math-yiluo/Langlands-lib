import Langlands.GroupScheme.Loop.Grassmannian
import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-! # Injective coefficient changes on the affine Grassmannian -/

universe u

open AlgebraicGeometry CategoryTheory

namespace Langlands.GroupScheme.Loop

/-- Passing to a larger coefficient algebra reflects equality of framed
torsor classes for affine flat groups locally of finite presentation. -/
def GrassmannianInjectiveStatement : Prop :=
  ∀ {k : CommRingCat.{u}} (G : GroupScheme (Spec (CommRingCat.of (PowerSeries k))))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {A B : CommAlgCat.{u} k} (f : A ⟶ B), Function.Injective f.hom →
      Function.Injective (mapGrassmannian G f)

end Langlands.GroupScheme.Loop

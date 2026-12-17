import Langlands.AlgebraicGeometry.Stacks.Proper

/-! # Finiteness of geometric arrows of a Deligne–Mumford stack -/

open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry Opposite

namespace Langlands.AlgebraicGeometry.Stacks

universe u

/-- Geometric arrows are finite for a Deligne–Mumford stack with
quasi-compact diagonal, in particular for a separated one. -/
def GeometricInertiaStatement : Prop :=
  ∀ (S : Scheme.{u}) (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u + 1, u + 1}),
    IsDeligneMumford F →
    (∀ (T : Over S) (x y : F.obj (.mk (op T))), ∃ A : AlgebraicSpace T.left,
      Nonempty (A.presheaf ≅ diagonalFiber F x y) ∧
        AlgebraicSpace.IsQuasiCompactMorphism (AlgebraicSpace.structuralMorphism A)) →
    ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (CommRingCat.of K) ⟶ S)
      (x y : F.obj (.mk (op (Over.mk s)))), Finite (x ⟶ y)

end Langlands.AlgebraicGeometry.Stacks

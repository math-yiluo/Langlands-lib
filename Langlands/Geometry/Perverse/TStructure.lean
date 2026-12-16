import Langlands.Geometry.Perverse.Basic
import Mathlib.CategoryTheory.Triangulated.TStructure.Heart
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT

/-! # From the degree-zero middle cut to the t-structure -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Pretriangulated
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

/-- Middle truncation triangles at a fixed cut, with the ambient distinguishedness test. -/
def HasMiddleCut (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u}) (n : ℤ) : Prop :=
  ∀ K : Db ℓ X, ∃ A B : Db ℓ X, le ℓ X n A ∧ ge ℓ X (n + 1) B ∧
    ∃ (f : A.obj ⟶ K.obj) (g : K.obj ⟶ B.obj) (h : B.obj ⟶ A.obj⟦(1 : ℤ)⟧),
      Triangle.mk f g h ∈ distTriang _

/-- A degree-zero cut suffices for the middle t-structure, all other cuts and
heart-valued perverse cohomology with the cohomological shift convention. -/
def MiddleStructureStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u}) [TopologicalSpace.NoetherianSpace X],
  HasMiddleCut ℓ X 0 →
    ∃ t : Triangulated.TStructure (Db ℓ X), t.le = le ℓ X ∧ t.ge = ge ℓ X ∧
      (∀ n : ℤ, HasMiddleCut ℓ X n) ∧
      ∀ n : ℤ, ∃ H : Db ℓ X ⥤ Heart ℓ X,
        Nonempty (H ⋙ (heart ℓ X).ι ≅ shiftFunctor (Db ℓ X) n ⋙ t.truncGELE 0 0)

end Langlands.Geometry.Perverse

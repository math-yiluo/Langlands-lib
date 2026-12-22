import Langlands.Ngo.Support.LocalCapLift

/-! # Exterior action on the rows of the perverse filtration -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj DirectSum
open Langlands.Geometry.Perverse

namespace Langlands.Ngo.Support

attribute [local instance 30000] adicDerived

/-- The row actions are the diagonal blocks of the action on the abutment.
The splitting can be chosen before the generators and their local lifts. -/
def CapRowsStatement : Prop :=
  ∀ (F : Type u) [Field F], IsFiniteOrGeometric F →
  ∀ (ℓ : ℕ) [Fact ℓ.Prime], ringChar F ≠ ℓ →
  ∀ (X : Scheme.{u}) [TopologicalSpace.NoetherianSpace X]
    (p : X ⟶ Spec (.of F)) [LocallyOfFiniteType p] [QuasiCompact p]
    (h : HasMiddleCut ℓ X 0) (C : Db ℓ X), VanishingSteps ℓ X h C →
    let B := fun n => (perverseCohomology ℓ X h n).obj C
    ∃ (a : ∀ n, (B n).obj⟦-n⟧ ⟶ C) (b : ∀ n, C ⟶ (B n).obj⟦-n⟧),
      PerverseSum ℓ C B a b ∧ ∀ x : X,
      let D := fun i : ℤ => supportRow ℓ B x (-i)
      ∃ e : stalkTotal ℓ C x ≃ₗ[PadicAlgCl ℓ] ⨁ i, D i,
        StalkRowCoordinates ℓ C B a b x e ∧
        ∀ (V : Type (u+1)) [AddCommGroup V] [Module (PadicAlgCl ℓ) V],
        let A := ExteriorAlgebra (PadicAlgCl ℓ) V
        ∀ [Module A (stalkTotal ℓ C x)] [IsScalarTower (PadicAlgCl ℓ) A (stalkTotal ℓ C x)],
          LocalCapLift ℓ C B x V →
          ∃ _ : ∀ i, Module A (D i),
            (∀ i, IsScalarTower (PadicAlgCl ℓ) A (D i)) ∧
            (∀ (i : ℤ) (q : A) (z : D i), q • z = e (q • e.symm (DirectSum.of D i z)) i) ∧
            TriangularGenerators V e ∧ ∀ i, RowLowering ℓ B x (-i) V

end Langlands.Ngo.Support

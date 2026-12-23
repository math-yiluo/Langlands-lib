import Langlands.Ngo.Support.StalkProductAction

/-! # Exterior action on a perverse row summand -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj DirectSum
open Langlands.Geometry.Perverse

namespace Langlands.Ngo.Support

attribute [local instance 30000] adicDerived

/-- The map on an ordinary stalk row induced column by column in the heart. -/
def supportRowMap (ℓ : ℕ) [Fact ℓ.Prime] {X : Scheme.{u}} (x : X) (m : ℤ)
    {B P : ℤ → Heart ℓ X} (f : ∀ n, B n ⟶ P n) :
    supportRow ℓ B x m →ₗ[PadicAlgCl ℓ] supportRow ℓ P x m :=
  DirectSum.lmap fun n => ((stalk ℓ X x m).map ((heart ℓ X).ι.map (f n))).hom

/-- Restrict a row action along perverse retracts whose projector commutes
with the exterior generators. Both maps of the retract become linear over
the exterior algebra, and the action retains its perverse degree. -/
def SupportRowRetractStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u}) (x : X) (m : ℤ)
    (B P : ℤ → Heart ℓ X) (r : ∀ n, Retract (B n) (P n))
    (V : Type (u+1)) [AddCommGroup V] [Module (PadicAlgCl ℓ) V],
    let A := ExteriorAlgebra (PadicAlgCl ℓ) V
    let s := supportRowMap ℓ x m fun n => (r n).i
    let p := supportRowMap ℓ x m fun n => (r n).r
    ∀ [Module A (supportRow ℓ P x m)] [IsScalarTower (PadicAlgCl ℓ) A (supportRow ℓ P x m)],
      RowLowering ℓ P x m V → CommutesWithGenerators V (s.comp p) →
      ∃ _ : Module A (supportRow ℓ B x m), IsScalarTower (PadicAlgCl ℓ) A (supportRow ℓ B x m) ∧
        RowLowering ℓ B x m V ∧
        ∃ (i : supportRow ℓ B x m →ₗ[A] supportRow ℓ P x m)
          (q : supportRow ℓ P x m →ₗ[A] supportRow ℓ B x m),
          Function.LeftInverse q i ∧ (∀ b, i b = s b) ∧ (∀ y, q y = p y)

end Langlands.Ngo.Support

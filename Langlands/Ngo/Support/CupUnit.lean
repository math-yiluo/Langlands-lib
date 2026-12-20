import Langlands.Ngo.Support.ProperCup

/-! # Detection of units in degree zero by rational points -/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj
open Langlands.Geometry.Perverse Langlands.CategoryTheory

universe u

namespace Langlands.Ngo.Support

attribute [local instance] cupAdditive

/-- A degree-zero cup class over an algebraically closed field is a unit
exactly when its restriction to every rational point is nonzero. -/
def CupUnitStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [IsAlgClosed K]
    [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)]
    (X : Over (Spec (.of K))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] (x : cupGroup ℓ X 0),
    let a := ShiftedEnd.incl (𝟙_ (Db ℓ X.left)) 0 x
    IsUnit a ↔ ∀ s : point K ⟶ X, cupPullback ℓ s a ≠ 0

end Langlands.Ngo.Support

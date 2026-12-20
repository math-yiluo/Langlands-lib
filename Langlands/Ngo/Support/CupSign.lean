import Langlands.Ngo.Support.CupScalar

/-! # Signs for the total cup ring -/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open Langlands.CategoryTheory Langlands.Geometry.Perverse

universe u

namespace Langlands.Ngo.Support

attribute [local instance] cupAdditive

/-- Homogeneous classes obey the Koszul sign rule, and odd classes square to zero. -/
def CupSignStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [Fact (ringChar K).Prime]
    [Fact (ringChar K ≠ ℓ)] (X : Over (Spec (.of K)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    (i : ℤ) (x : cupGroup ℓ X i),
    let a := ShiftedEnd.incl (𝟙_ (Db ℓ X.left)) i x
    (∀ (j : ℤ) (y : cupGroup ℓ X j),
      let b := ShiftedEnd.incl (𝟙_ (Db ℓ X.left)) j y
      a * b = (i * j).negOnePow • (b * a)) ∧
    (Odd i → a * a = 0)

end Langlands.Ngo.Support

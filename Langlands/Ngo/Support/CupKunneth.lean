import Langlands.Ngo.Support.CupScalar

/-! # Künneth expansions for cup products with a proper factor -/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open Langlands.Geometry.Perverse Langlands.CategoryTheory

universe u

namespace Langlands.Ngo.Support

attribute [local instance] cupAdditive

/-- A homogeneous basis on a proper first factor gives unique expansions
on every product, with the coefficients from the second factor on the right. -/
def CupKunnethStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [IsSepClosed K]
    [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)]
    (X : Over (Spec (.of K))) [IsProper X.hom],
    ∃ (I : Type) (_ : Fintype I) (d : I → ℤ) (x : ∀ j, cupGroup ℓ X (d j)),
      let b := fun j => ShiftedEnd.incl (𝟙_ (Db ℓ X.left)) (d j) (x j)
      Function.Bijective (fun c : I → PadicAlgCl ℓ => ∑ j, b j * cupScalar ℓ X (c j)) ∧
      ∀ (Y Z : Over (Spec (.of K))) [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
        [IsSeparated Y.hom] [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
        [IsSeparated Z.hom] (p : Z ⟶ X) (q : Z ⟶ Y),
        IsPullback p q (toPoint X) (toPoint Y) →
        Function.Bijective (fun y : I → cupRing ℓ Y =>
          ∑ j, cupPullback ℓ p (b j) * cupPullback ℓ q (y j))

end Langlands.Ngo.Support

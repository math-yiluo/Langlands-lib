import Langlands.Ngo.Support.CupScalar

/-! # Evaluation of cup classes at a rational point -/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj
open Langlands.Geometry.Perverse Langlands.CategoryTheory

universe u

namespace Langlands.Ngo.Support

attribute [local instance] cupAdditive

/-- The point has only scalar classes. Evaluation kills nonzero degrees and
recovers every degree-zero class on a connected scheme. -/
def CupAugmentationStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [IsSepClosed K]
    [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)],
    Function.Bijective (cupScalar ℓ (point K)) ∧
    ∀ (X : Over (Spec (.of K))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
      [IsSeparated X.hom],
      (∀ i < 0, Subsingleton (cupGroup ℓ X i)) ∧
      ∀ s : point K ⟶ X, ∃ ε : cupRing ℓ X →+* PadicAlgCl ℓ,
        (∀ x, cupPullback ℓ s x = cupScalar ℓ (point K) (ε x)) ∧
        (∀ c, ε (cupScalar ℓ X c) = c) ∧
        (∀ i, i ≠ 0 → ∀ x : cupGroup ℓ X i,
          ε (ShiftedEnd.incl (𝟙_ (Db ℓ X.left)) i x) = 0) ∧
        (ConnectedSpace X.left → ∀ x : cupGroup ℓ X 0,
          let a := ShiftedEnd.incl (𝟙_ (Db ℓ X.left)) 0 x
          cupScalar ℓ X (ε a) = a)

end Langlands.Ngo.Support

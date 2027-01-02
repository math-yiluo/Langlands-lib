import Langlands.Stabilization.Descent.NonstandardCoverTriple
import Langlands.Stabilization.Descent.NonstandardLeviCriterion
import Langlands.Stabilization.Descent.NonstandardSubstitution
import Langlands.Endoscopy.Nonstandard.TripleLevi

/-! # Restricting the ambient triple to the simply connected covers of two faces -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Langlands.Stabilization.Descent.Nonstandard

open Global Endoscopy.Nonstandard

universe u

namespace Bound.LeviFace

variable {F : Type} [Field F] {A B C D : Pinned F}

/-- Correspondence of both full signed root systems in the ambient triple. -/
def Corresponding (X : LeviFace A C) (Y : LeviFace B D) (U : Triple C D) : Prop :=
  Set.range Y.face.index = U.τ ⁻¹' Set.range X.face.index

/-- The composite from the derived cover into the ambient torus. -/
def ambientPush (X : LeviFace A C) (y : A.datum.YQ) : C.datum.YQ :=
  X.face.push.baseChange ℤ ℚ _ _ (X.cover.e.baseChange ℚ y)

/-- The cocharacter square and the signed roots with their original factors. -/
def Restriction (X : LeviFace A C) (Y : LeviFace B D) (U : Triple C D) (T : Triple A B) : Prop :=
  (∀ y, Y.ambientPush (T.j.push y) = U.j.push (X.ambientPush y)) ∧
  ∀ i, X.index (T.τ i) = U.τ (Y.index i) ∧ T.b i = U.b (Y.index i)

end Bound.LeviFace

open Langlands.Stabilization.Descent.Nonstandard.Bound

/-- The induced triple in VII.9.3 and the strict induction used in VII.9.5. -/
def NonstandardRestrictionStatement : Prop :=
  (∀ (F : Type) [Field F] [CharZero F] (A B C D : Pinned F) (U : Triple C D)
      (X : LeviFace A C) (Y : LeviFace B D),
    (X.Corresponding Y U ↔ ∃! T : Triple A B, X.Restriction Y U T) ∧
    (∀ L : LeviTriple X.levi Y.levi, U.toLeviTriple.Restricts X.face Y.face L →
      ∀ T : Triple A B, X.Restriction Y U T ↔ CoverIsogeny.Induced L X.cover Y.cover T) ∧
    ∀ T : Triple A B, X.Restriction Y U T →
      X.Corresponding Y U ∧ X.Match Y T U ∧ (X.Proper ↔ Y.Proper) ∧
      inductionBound T ≤ inductionBound U ∧
      (OneOrbit D → (inductionBound T < inductionBound U ↔ X.Proper ∧ ¬SameCartan U))) ∧
  (∀ (M : Presentations.{u}) (F : Type) [Field F] [NumberField F]
      (A B C D : Pinned F) (U : Triple C D) (X : LeviFace A C) (Y : LeviFace B D),
    X.Corresponding Y U → OneOrbit D → X.Proper → ¬SameCartan U → M.Below (inductionBound U) →
    ∃ T : Triple A B, X.Restriction Y U T ∧ inductionBound T < inductionBound U ∧
      ∀ (S : Finset (Place F)) (good : GoodPlaces T S),
        let R := M.atTriple F A B T S good
        R.D.Correspond R.C R.E)

end Langlands.Stabilization.Descent.Nonstandard

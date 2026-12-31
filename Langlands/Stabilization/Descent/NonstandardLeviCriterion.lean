import Langlands.Stabilization.Descent.NonstandardLeviBound

/-! # Cartan criterion for strict induction on corresponding Levi covers -/

namespace Langlands.Stabilization.Descent.Nonstandard

open Endoscopy.Nonstandard

namespace Bound

variable {F : Type} [Field F] {A B C D : Pinned F}

/-- The simple Cartan matrices agree under the given root correspondence. -/
def SameCartan (T : Triple A B) : Prop :=
  ∀ i j : Vertex B, A.datum.datum.pairing (T.τ i.val) (T.τ j.val) =
    B.datum.datum.pairing i.val j.val

/-- The two Levi inclusions commute with the correspondences on simple roots. -/
def LeviFace.Match (X : LeviFace A C) (Y : LeviFace B D)
    (T : Triple A B) (U : Triple C D) : Prop :=
  ∀ i : Vertex B, U.τ (Y.index i.val) = X.index (T.τ i.val)

end Bound

open Langlands.Stabilization.Descent.Nonstandard.Bound

/-- The strict step of VII.9.5 on a single orbit of components,
with compatibility of scales deduced from the two Cartan matrices. -/
def NonstandardLeviCriterionStatement : Prop :=
  ∀ (F : Type) [Field F] (C D : Pinned F) (U : Triple C D),
    (inductionBound U = 0 ↔ SameCartan U) ∧
    ∀ (A B : Pinned F) (T : Triple A B) (X : LeviFace A C) (Y : LeviFace B D),
      X.Match Y T U → (X.Proper ↔ Y.Proper) ∧ Y.Compatible T U ∧
        inductionBound T ≤ inductionBound U ∧
        (OneOrbit D → (inductionBound T < inductionBound U ↔ X.Proper ∧ ¬SameCartan U))

end Langlands.Stabilization.Descent.Nonstandard

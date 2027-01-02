import Langlands.Stabilization.Descent.NonstandardRestriction
import Langlands.Endoscopy.Weighted.StandardCorootFace
import Langlands.Endoscopy.Weighted.RegularDistributionTransfer

/-! # A finite common action and coroot coefficient for two standard faces -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace Langlands.Stabilization.Descent.Nonstandard

open Endoscopy.Nonstandard Endoscopy.Weighted
open Langlands.Stabilization.Descent.Nonstandard.Bound

namespace Bound

variable {F : Type} [Field F] {A B C D : Pinned F}

/-- A common finite quotient of the two actions of the absolute Galois group. -/
structure FaceAction (U : Triple C D) where
  Γ : Type
  [group : Group Γ]
  [finite : Finite Γ]
  π : Gal(AlgebraicClosure F/F) →* Γ
  onto : Function.Surjective π
  smooth : IsOpen (π.ker : Set Gal(AlgebraicClosure F/F))
  ρ : CommonAction U.j Γ
  first : ∀ σ, C.pin.galoisAction σ = ρ.first (π σ)
  second : ∀ σ, D.pin.galoisAction σ = ρ.second (π σ)

attribute [instance] FaceAction.group FaceAction.finite

/-- The root sets in the common action are those of the prescribed faces. -/
structure LeviFace.Pair (X : LeviFace A C) (Y : LeviFace B D) {U : Triple C D}
    (P : FaceAction U) where
  M : LeviPair P.ρ
  first : M.first = Set.range X.face.index
  second : M.second = Set.range Y.face.index

end Bound

/-- Existence of the finite action and the standard Levi pair. Every matching
recovers the ambient scales and computes the same coefficient. -/
def NonstandardFacePairStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (A B C D : Pinned F) (U : Triple C D)
    (X : LeviFace A C) (Y : LeviFace B D),
    Nonempty (FaceAction U) ∧
    ∀ P : FaceAction U, (X.Corresponding Y U → Nonempty (X.Pair Y P)) ∧
    ∀ Z : X.Pair Y P, StandardCorootPair Z.M ∧
      (∃ Ω : Type, Finite Ω ∧ Nonempty (SimpleCorootMatching Z.M Ω)) ∧
      ∀ {Ω : Type} [Fintype Ω] (q : SimpleCorootMatching Z.M Ω),
        (∀ i, (q.e i).val = U.τ.symm i.val ∧ q.b (q.orbit i) = U.b (q.e i).val) ∧
        (q.L ≠ Set.univ ↔ X.Proper) ∧
        Nonempty (matchedCenter q).Clearing ∧
        ∀ N : (matchedCenter q).Clearing, N.coefficient = P.ρ.coefficient Z.M

end Langlands.Stabilization.Descent.Nonstandard

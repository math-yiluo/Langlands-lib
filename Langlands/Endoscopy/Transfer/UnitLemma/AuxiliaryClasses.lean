import Langlands.Endoscopy.SimultaneousTransfer.MatchingRows

/-! # Projection of the rational points of an auxiliary stable class -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Transfer.UnitLemma
open Langlands.GroupScheme SimultaneousTransfer
universe u

/-- Waldspurger §5.1 (5) on every strongly ambient-regular row. Projection
is bijective on rational points of the geometric classes, detects rational
conjugation, and takes a transversal to a transversal. -/
def AuxiliaryClassesStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F]
    {G H J : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} (N : NormData α θ)
    (E : Auxiliary θ φ) (p : N.rows E),
    let a := p.val.val
    let b := E.project a
    let C := {x | geometricConjugate φ a x}
    let D := {y | geometricConjugate θ b y}
    (∀ P : E.Projection p.val, IsTorus P.Z) ∧
    Set.BijOn E.project C D ∧
    (∀ x ∈ C, ∀ y ∈ C, ∀ z : rationalPoints J,
      (rationalTwist φ).conj z x = y ↔
        (rationalTwist θ).conj (E.project z) (E.project x) = E.project y) ∧
    ∃ h : Nonempty (RegularModel θ b), ∀ R : StableRepresentatives φ p.val,
      ∃ T : StableRepresentatives θ ⟨b, h⟩, ∃ e : ↥R.reps ≃ ↥T.reps,
        ∀ r, (e r).val.val = E.project r.val.val

end Langlands.Endoscopy.Transfer.UnitLemma

import Langlands.Endoscopy.SimultaneousTransfer.GeometricNorm
import Langlands.Endoscopy.SimultaneousTransfer.Auxiliary

/-! # Projecting stable representatives on strong rows -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Transfer
open Langlands.GroupScheme SimultaneousTransfer
universe u

/-- On a strong row the projection identifies the rational points of geometric
classes and preserves transversals. The full and neutral centralizers downstairs
coincide throughout that class. -/
def AuxiliaryClassesStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F]
    {G H J : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} (N : NormData α θ) (E : Auxiliary θ φ)
    (p : Regular φ), N.Strong (E.project p.val) →
      (∀ q : Regular φ, geometricConjugate φ p.val q.val → ∀ P : E.Projection q,
        neutralPoints P.i = (rationalTwist θ).centralizer (E.project q.val)) ∧
      Set.BijOn E.project {q | geometricConjugate φ p.val q}
        {y | geometricConjugate θ (E.project p.val) y} ∧
      ∀ (T : StableRepresentatives φ p) (y : rationalPoints H),
        geometricConjugate θ (E.project p.val) y ↔
          ∃! q : ↥T.reps, ∃ h : rationalPoints H,
            (rationalTwist θ).conj h (E.project q.val.val) = y

end Langlands.Endoscopy.Transfer

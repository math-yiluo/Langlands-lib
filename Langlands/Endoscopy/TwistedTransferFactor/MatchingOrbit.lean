import Langlands.Endoscopy.SimultaneousTransfer.MatchingRows

/-! # Invariance of the support in twisted transfer -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme SimultaneousTransfer

universe u

/-- The chart, row and support assertions separate geometric matching from
existence of rational regular models. The last assertion includes nonregular points. -/
def MatchingOrbitStatement : Prop :=
  ∀ {F : Type u} [Field F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} (N : NormData α θ) (E : Auxiliary θ φ),
    (∀ d e, geometricConjugate θ d e → (N.Strong d ↔ N.Strong e) ∧
      ∀ p q, geometricConjugate α p q → (N.Related d p ↔ N.Related e q)) ∧
    ∀ (δ ε : Regular φ) (c : rationalPoints E.C.toGrp),
      geometricConjugate φ (E.includeCenter c * δ.val) ε.val →
      (δ ∈ N.rows E ↔ ε ∈ N.rows E) ∧
      (∀ p q : Regular α, geometricConjugate α p.val q.val →
        (p.val ∈ N.locus E δ ↔ q.val ∈ N.locus E ε)) ∧
      ∀ x p : rationalPoints G, p ∈ N.locus E δ ↔ (rationalTwist α).conj x p ∈ N.locus E ε

end Langlands.Endoscopy.TwistedTransferFactor

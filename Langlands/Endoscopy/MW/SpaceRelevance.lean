import Langlands.Endoscopy.MW.LeviCorrespondence
import Langlands.Endoscopy.MW.RationalDiagram

/-! # Relevance on the induced spaces of a Levi embedding -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open SimultaneousTransfer SpaceNorm
attribute [local instance] geometricAffine
set_option maxHeartbeats 1000000

/-- A rational pair of the Levi space which also gives a rational pair
of the ambient space under the specified embedding. -/
def SpaceNorm.CommonPair {F : Type} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {α : G ≅ G}
    (A : LeviSpace α) (B : ParabolicPair H) [IsAffineHom A.M.X.hom] [IsAffineHom B.M.X.hom]
    (n : NormChart (geometricTwist A.origin.actM) (Iso.refl (geometricGroup B.M)))
    (N : NormChart (geometricTwist α) (Iso.refl (geometricGroup H)))
    (S : EndoscopicSpace n.P A.origin.actM B.M) (T : EndoscopicSpace N.P α H)
    (f : S.Points → T.Points) : Prop :=
  ∃ (a : S.Fixed) (b : T.Fixed) (p : rationalPoints A.M),
    b.val = f a.val ∧ (a, p) ∈ D n S ∧ (b, A.normInclusion.rational p) ∈ D N T

/-- The rational correspondence at a fixed origin computes relevance.
For a Levi embedding the smaller space is relevant exactly when the
two induced spaces have a common strongly regular pair. -/
def SpaceRelevanceStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {α : G ≅ G},
    (∀ [LocallyOfFiniteType G.X.hom]
      (N : NormChart (geometricTwist α) (Iso.refl (geometricGroup H)))
      (T : EndoscopicSpace N.P α H) (b : T.Fixed) (θ : H ≅ H) (d : NormData α θ),
      AtFixed N T b θ d → ∀ V, T.Restricts V →
        (∀ δ p, (V.chart b δ, p) ∈ D N T ↔ LeviNorm.D d.chart δ p) ∧
        (Relevant N T ↔ LeviNorm.Relevant d.chart)) ∧
    ∀ (A : LeviSpace α) (B : ParabolicPair H) [IsAffineHom A.M.X.hom] [IsAffineHom B.M.X.hom]
      (n : NormChart (geometricTwist A.origin.actM) (Iso.refl (geometricGroup B.M)))
      (N : NormChart (geometricTwist α) (Iso.refl (geometricGroup H)))
      (S : EndoscopicSpace n.P A.origin.actM B.M) (T : EndoscopicSpace N.P α H)
      (f : S.Points → T.Points), FiniteGeometricOuterOrder α →
      LeviNorm.Correspondence A B n N S T f →
      (Relevant n S ↔ CommonPair A B n N S T f) ∧ (Relevant n S → Relevant N T)

end Langlands.Endoscopy.MW

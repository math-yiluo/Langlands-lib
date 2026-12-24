import Langlands.Endoscopy.Transfer.OrdinaryDiscriminant
import Langlands.Endoscopy.GeometricTransfer.ArchMatching

/-! # Moving determinants and central auxiliary extensions -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Transfer
open Langlands.GroupScheme SimultaneousTransfer

universe u

/-- Projection of the stable discriminant to the endoscopic group, the stable-row
comparison in the archimedean case, and the ordinary archimedean factor IV. -/
def AuxiliaryDiscriminantStatement : Prop :=
  (∀ {F : Type u} [Field F] [CharZero F] {H J : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom H.X.hom] [IsAffineHom J.X.hom]
    [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
    {θ : H ≅ H} {φ : J ≅ J} (E : Auxiliary θ φ) (p q : Regular φ),
    geometricConjugate φ p.val q.val →
      movingDet (adjointDifferential θ (E.project q.val)) =
        movingDet (adjointDifferential φ p.val)) ∧
  (∀ {F : Type u} [RCLike F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom J.X.hom]
    [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
    {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} (N : NormData α θ) (E : Auxiliary θ φ)
    (T : ∀ p : Regular φ, StableRepresentatives φ p),
    GeometricTransfer.ArchIntegrals.SameRoots (E := E) N T) ∧
  (Ordinary.OrdinaryDiscriminantStatement.{u} →
    ∀ {F K : Type u} [RCLike F] [Field K] [Algebra F K]
      {G G₀ H J : GroupScheme (Spec (CommRingCat.of F))}
      [IsAffineHom G.X.hom] [IsAffineHom G₀.X.hom] [IsAffineHom H.X.hom] [IsAffineHom J.X.hom]
      [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
      {φ : J ≅ J} (N : NormData (Iso.refl G) (Iso.refl H)) (E : Auxiliary (Iso.refl H) φ)
      (δ : Regular φ) (p : Regular (Iso.refl G))
      {T TH : CommGroupScheme (Spec (CommRingCat.of F))}
      (i : T.toGrp ⟶ G₀) (j : TH.toGrp ⟶ H) (f : TH ⟶ T) (γH : Lie.AffinePoints TH.toGrp F),
      Ordinary.Presentation K p.val i (TransferFactor.pointImage f γH) →
      Ordinary.Presentation K (E.project δ.val) j γH →
      Archimedean.sourceRoot N p / Archimedean.targetRoot δ =
        TransferFactor.deltaIVOf K (NormedField.toAbsoluteValue F) i j f γH ^ Module.finrank ℝ F)

end Langlands.Endoscopy.Transfer

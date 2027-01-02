import Langlands.Endoscopy.TwistedTransferFactor.Fourth
import Langlands.Endoscopy.Transfer.OrdinaryDiscriminant

/-! # The fourth factor for the identity twist -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor
open Langlands.GroupScheme SimultaneousTransfer Transfer.Ordinary
universe u

set_option maxHeartbeats 800000 in
/-- The identity twist has no moving torus contribution. In ordinary torus
presentations the resulting KS quotient is the Langlands–Shelstad factor IV. -/
def IdentityFourthStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [LocallyOfFiniteType G.X.hom],
  (∀ {θ : H ≅ H} (N : NormData (Iso.refl G) θ),
    N.det = 1 ∧
    (∀ p, ksDet N p = movingDet (adjointDifferential (Iso.refl G) p)) ∧
    ∀ [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F],
      N.twistRoot = 1 ∧
      ∀ [LocallyOfFiniteType H.X.hom] {J : GroupScheme (Spec (CommRingCat.of F))}
        {φ : J ≅ J} (E : Auxiliary θ φ) (δ : Regular φ) (p : Regular (Iso.refl G)),
        ksFourth N E δ p = Transfer.deltaIV (Iso.refl G) E δ p) ∧
  ∀ [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [LocallyOfFiniteType H.X.hom] (K : Type u) [Field K] [Algebra F K]
    {G₀ J : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G₀.X.hom]
    {φ : J ≅ J} (N : NormData (Iso.refl G) (Iso.refl H))
    (E : Auxiliary (Iso.refl H) φ) (δ : Regular φ) (p : Regular (Iso.refl G))
    {T TH : CommGroupScheme (Spec (CommRingCat.of F))}
    (i : T.toGrp ⟶ G₀) (j : TH.toGrp ⟶ H) (f : TH ⟶ T) (γH : Lie.AffinePoints TH.toGrp F),
    Presentation K p.val i (TransferFactor.pointImage f γH) →
    Presentation K (E.project δ.val) j γH →
    ksFourth N E δ p =
      (TransferFactor.deltaIVOf K (LocalField.residueNormalizedAbsoluteValue F) i j f γH : ℂ)

end Langlands.Endoscopy.TwistedTransferFactor

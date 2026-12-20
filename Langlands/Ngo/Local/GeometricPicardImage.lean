import Langlands.Ngo.Local.AuxiliaryArcImage
import Langlands.Ngo.Local.GeometricPicard

/-! # The auxiliary image for the local Picard group of a regular centralizer -/

noncomputable section
universe u q z

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.GroupScheme.Loop Langlands.GroupScheme.ActionStabilizer

namespace Langlands.Ngo.Local

open Langlands.Endoscopy.ConnectedCentreDatum Langlands.Ngo.Cameral FppfTorsor

set_option maxHeartbeats 3200000 in
/-- The local Picard group embeds into the auxiliary one. In the coordinates
of any cameral lift its component image is the image on inertia coinvariants. -/
def GeometricPicardImageStatement : Prop :=
  ∀ {K : Type u} [Field K] [IsAlgClosed K] {G : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom G.X.hom] (p : SplitPinning G), GoodCharacteristic K p.base →
    ∀ b : SchemeAction G (Lie.vectorScheme G), Lie.RepresentsAdjoint G b →
    ∀ χ : Lie.vectorScheme G ⟶ toralBase K p.rootDatum, IsCharacteristicMap p χ →
    ∀ ε : toralBase K p.rootDatum ⟶ Lie.vectorScheme G, IsKostantSection p χ ε →
    ∀ a : DiscParameter K p, GenericRegular p a →
    let D := datumOfPinning p
    let c := discCoordinates p a
    ∃ (_ : Smooth (regularCentralizer b ε).X.hom) (hJ : IsCommMonObj (regularCentralizer b ε).X),
    let J : CommGroupScheme (Spec (CommRingCat.of (toralInvariants K D.datum))) :=
      { toGrp := regularCentralizer b ε, comm := hJ }
    ∃ e : affinePointFunctor J.toGrp ≅ Cameral.rootFunctor K D.datum,
    Cameral.IsComparison p b ε (e.hom ≫ Cameral.inclusion K D.datum) ∧
    let H := arcGroup c J
    let j := arcRootComparison (J := J) c e
    ∃ (_ : Module.Finite (PowerSeries K) (cameralAlgebra c))
      (_ : IsAffine H.toGrp.X.left) (_ : Smooth H.toGrp.X.hom)
      (hj : IsIso (Functor.whiskerLeft (AffineWeil.restrictScalars (PowerSeries K) (LaurentSeries K)) j)),
      haveI : IsAffineHom H.toGrp.X.hom := isAffineHom_of_isAffine _
      H.toGrp = localCentralizer p b ε a ∧
      Picard.functorOfTwists twistedTorsorStatement H.toGrp = localPicard p b ε a ∧
      (∃ x, IsCameralLift c x) ∧
      let c₁ := c.comp (auxiliaryBase K D)
      ∃ (J₁ : CommGroupScheme (Spec (CommRingCat.of (toralInvariants K (datum D)))))
        (_ : IsAffine J₁.toGrp.X.left) (_ : Smooth J₁.toGrp.X.hom)
        (e₁ : affinePointFunctor J₁.toGrp ≅ rootFunctor K (datum D)),
      let H₁ := arcGroup c₁ J₁
      let j₁ := arcRootComparison (J := J₁) c₁ e₁
      let C := (Diagonalizable.groupScheme (CommRingCat.of (PowerSeries K)) (Q D)).toGrp
      ∃ (_ : IsAffine H₁.toGrp.X.left) (_ : Smooth H₁.toGrp.X.hom)
        (i : H.toGrp ⟶ H₁.toGrp) (t : H₁.toGrp ⟶ C),
      haveI : IsAffineHom H₁.toGrp.X.hom := isAffineHom_of_isAffine _
      Mono i.hom.hom ∧ IsSplitTorus C ∧ Smooth t.hom.hom.left ∧ Surjective t.hom.hom.left ∧
      (∀ (T : Over (Spec (CommRingCat.of (PowerSeries K)))) (g : T ⟶ H₁.toGrp.X),
        g ≫ t.hom.hom = 1 ↔ g ∈ (SubgroupFunctor.range i).carrier T) ∧
      ∀ x, IsCameralLift c x → ∃ h : HasFreeOrbit (LaurentSeries K) (toralAction K D.datum) x,
        (∀ x', IsCameralLift c x' → ∃! w, x.comp (toralAction K D.datum w) = x') ∧
        HasArcMonodromy.{u,q} D c x h ∧ CameralDualResult.{u,u,q,z} D c x h H j hj ∧
        HasAuxiliaryArcImage D (cameralMonodromy D.datum x h) c x H.toGrp H₁.toGrp i
          (weilLoop j) (weilLoop j₁)

end Langlands.Ngo.Local

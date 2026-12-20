import Langlands.Ngo.Local.AuxiliaryCameralCover
import Langlands.Ngo.Local.AuxiliaryPicardComparison
import Langlands.Ngo.Local.CameralDuals

/-! # The auxiliary image on components for a pointed cameral arc -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj TensorProduct
open Langlands.GroupScheme Langlands.GroupScheme.Loop Langlands.GroupScheme.FppfTorsor
open Langlands.GroupScheme.IdentityComponent Langlands.Topology

namespace Langlands.Ngo.Local

open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum
open Langlands.Ngo.Cameral Multiplicative

universe u v g z

/-- The component quotient is given by a branch inducing the prescribed
geometric lift, with inertia acting on the specified intermediate field. -/
def RealizesPointedComponents {K : Type u} [Field K] [IsAlgClosed K]
    (D : BasedDatum.{v,u,u}) (π : Inertia K →* D.datum.weylGroup)
    (E : IntermediateField (LaurentSeries K) (GeometricClosure K))
    [FiniteDimensional (LaurentSeries K) E] [IsGalois (LaurentSeries K) E]
    (a : toralInvariants K D.datum →ₐ[K] PowerSeries K)
    (x : toralAlgebra K D.X →ₐ[K] GeometricClosure K)
    (G : GroupScheme (Spec (CommRingCat.of (PowerSeries (CommRingCat.of K)))))
    [IsCommMonObj G.X] [Smooth G.X.hom] [IsAffineHom G.X.hom]
    (l : (loop G).obj (CommAlgCat.of (CommRingCat.of K) K) →*
      FixedWeil.points (cameralAction a) (characterAction D.datum)
        (CommAlgCat.of (CommRingCat.of (PowerSeries K)) (LaurentSeries K)))
    (P : IndSchemePresentation (grassmannian G)) :
    let A := CommAlgCat.of (CommRingCat.of K) K
    let Y := (Picard.functorOfTwists twistedTorsorStatement G).obj A
    letI : TopologicalSpace Y := P.geometricTopology
    ∀ [SeparatelyContinuousMul Y],
      (Multiplicative (cocharacterRep D π).Coinvariants →* ComponentGroup Y) → Prop := by
  intro A Y
  letI : TopologicalSpace Y := P.geometricTopology
  intro _ q
  exact ∃ y : LaurentSeries K ⊗[PowerSeries K] cameralAlgebra a →ₐ[LaurentSeries K] E,
    (∀ f, (y (1 ⊗ₜ[PowerSeries K] cameralFunction a f)).val = x f) ∧
    RealizesCameralComponents D (AlgEquiv.restrictNormalHom E) π
      ((componentProjection Y).comp (picardLoop twistedTorsorStatement G A))
      (fun w => weilGenericEval (cameralAction a) (characterAction D.datum) y (l w)) q

set_option maxHeartbeats 1400000 in
/-- The geometric Picard comparison with the auxiliary root group for all
choices of point, computed over the common monodromy field. -/
def HasAuxiliaryArcImage {K : Type u} [Field K] [IsAlgClosed K]
    (D : BasedDatum.{v,u,u}) (π : Inertia K →* D.datum.weylGroup)
    (a : toralInvariants K D.datum →ₐ[K] PowerSeries K)
    (x : toralAlgebra K D.X →ₐ[K] GeometricClosure K)
    (H G : GroupScheme (Spec (CommRingCat.of (PowerSeries (CommRingCat.of K)))))
    [IsCommMonObj H.X] [IsCommMonObj G.X] [Smooth H.X.hom] [Smooth G.X.hom]
    [IsAffineHom H.X.hom] [IsAffineHom G.X.hom] (i : H ⟶ G)
    (l : (loop H).obj (CommAlgCat.of (CommRingCat.of K) K) →*
      FixedWeil.points (cameralAction a) (characterAction D.datum)
        (CommAlgCat.of (CommRingCat.of (PowerSeries K)) (LaurentSeries K)))
    (l₁ : (loop G).obj (CommAlgCat.of (CommRingCat.of K) K) →*
      FixedWeil.points (cameralAction (a.comp (auxiliaryBase K D))) (characterAction (datum D))
        (CommAlgCat.of (CommRingCat.of (PowerSeries K)) (LaurentSeries K))) : Prop :=
  let E := monodromyField π
  let π₁ := auxiliaryWeyl D π
  let a₁ := a.comp (auxiliaryBase K D)
  let x₁ := x.comp (auxiliaryRestriction K D)
  IsCameralLift a₁ x₁ ∧
  (∃ h₁ : HasFreeOrbit (LaurentSeries K) (toralAction K (datum D)) x₁,
    cameralMonodromy (datum D) x₁ h₁ = π₁) ∧ monodromyField π₁ = E ∧
  ∃ (_ : FiniteDimensional (LaurentSeries K) E) (_ : IsGalois (LaurentSeries K) E)
    (P : IndSchemePresentation (grassmannian H)) (U : IndSchemePresentation (grassmannian G)),
  P.FiniteType ∧ U.FiniteType ∧
  let A := CommAlgCat.of (CommRingCat.of K) K
  let X := (Picard.functorOfTwists twistedTorsorStatement H).obj A
  let Y := (Picard.functorOfTwists twistedTorsorStatement G).obj A
  letI : TopologicalSpace X := P.geometricTopology
  letI : TopologicalSpace Y := U.geometricTopology
  ∃ (_ : SeparatelyContinuousMul X) (_ : SeparatelyContinuousMul Y)
    (q : Multiplicative (cocharacterRep D π).Coinvariants →* ComponentGroup X)
    (q₁ : Multiplicative (cocharacterRep (auxiliary D) π₁).Coinvariants →* ComponentGroup Y),
    RealizesPointedComponents D π E a x H l P q ∧
    RealizesPointedComponents (auxiliary D) π₁ E a₁ x₁ G l₁ U q₁ ∧
    (∀ m, q m = 1 ↔ coinvariantMap D π m.toAdd = 0) ∧
    RealizesAuxiliaryImage D π twistedTorsorStatement i P U q q₁

set_option maxHeartbeats 1600000 in
/-- A single auxiliary embedding of disc groups computes the component
image at every free lift with the cameral component and dual description. -/
def AuxiliaryArcImageStatement : Prop :=
  ∀ {K : Type u} [Field K] [IsAlgClosed K] (D : BasedDatum.{v,u,u}), GoodCharacteristic K D.base →
    ∀ (a : toralInvariants K D.datum →ₐ[K] PowerSeries K)
      [Module.Finite (PowerSeries K) (cameralAlgebra a)], a (rootDiscriminant K D.datum) ≠ 0 →
    ∀ (J : CommGroupScheme (Spec (CommRingCat.of (toralInvariants K D.datum))))
      [IsAffine J.toGrp.X.left] [Smooth J.toGrp.X.hom]
      (e : affinePointFunctor J.toGrp ≅ rootFunctor K D.datum),
    let H := arcGroup a J
    let j := arcRootComparison (J := J) a e
    ∀ [IsAffine H.toGrp.X.left] [Smooth H.toGrp.X.hom]
      (hj : IsIso (Functor.whiskerLeft (AffineWeil.restrictScalars (PowerSeries K) (LaurentSeries K)) j)),
    haveI : IsAffineHom H.toGrp.X.hom := isAffineHom_of_isAffine _
    let a₁ := a.comp (auxiliaryBase K D)
    ∃ (J₁ : CommGroupScheme (Spec (CommRingCat.of (toralInvariants K (datum D)))))
      (_ : IsAffine J₁.toGrp.X.left) (_ : Smooth J₁.toGrp.X.hom)
      (e₁ : affinePointFunctor J₁.toGrp ≅ rootFunctor K (datum D)),
    let G := arcGroup a₁ J₁
    let j₁ := arcRootComparison (J := J₁) a₁ e₁
    let C := (Diagonalizable.groupScheme (CommRingCat.of (PowerSeries K)) (Q D)).toGrp
    ∃ (_ : IsAffine G.toGrp.X.left) (_ : Smooth G.toGrp.X.hom)
      (i : H.toGrp ⟶ G.toGrp) (p : G.toGrp ⟶ C),
    haveI : IsAffineHom G.toGrp.X.hom := isAffineHom_of_isAffine _
    Mono i.hom.hom ∧ IsSplitTorus C ∧ Smooth p.hom.hom.left ∧ Surjective p.hom.hom.left ∧
    (∀ (T : Over (Spec (CommRingCat.of (PowerSeries K)))) (g : T ⟶ G.toGrp.X),
      g ≫ p.hom.hom = 1 ↔ g ∈ (SubgroupFunctor.range i).carrier T) ∧
    ∀ (x : toralAlgebra K D.X →ₐ[K] GeometricClosure K), IsCameralLift a x →
      ∀ h : HasFreeOrbit (LaurentSeries K) (toralAction K D.datum) x,
      CameralDualResult.{u,v,g,z} D a x h H j hj →
      HasAuxiliaryArcImage D (cameralMonodromy D.datum x h) a x H.toGrp G.toGrp i
        (weilLoop j) (weilLoop j₁)

end Langlands.Ngo.Local

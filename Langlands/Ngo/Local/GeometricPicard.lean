import Langlands.Ngo.Local.CameralDuals
import Langlands.Ngo.Local.ArcCentre
import Langlands.Ngo.Local.ArithmeticMonodromy
import Langlands.Ngo.Local.DiscArc
import Langlands.Ngo.CameralFactorization

/-! # Geometric local Picard groups of the regular centralizer -/

noncomputable section
universe u q z

open CategoryTheory _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj TensorProduct
open Langlands.GroupScheme Langlands.GroupScheme.Loop Langlands.GroupScheme.ActionStabilizer

namespace Langlands.Ngo.Local

open Langlands.Endoscopy.Nonstandard FppfTorsor

/-- The arithmetic lift on the datum is determined by its coset and by the
chosen point. Its restriction to inertia is the monodromy of this point. -/
def HasArcMonodromy {K : Type u} [Field K] (D : BasedDatum.{u,u,u})
    (a : toralInvariants K D.datum →ₐ[K] PowerSeries K)
    (x : toralAlgebra K D.X →ₐ[K] GeometricClosure K)
    (h : HasFreeOrbit (LaurentSeries K) (toralAction K D.datum) x) : Prop :=
    ∀ {Γ : Type q} [Group Γ] (N : Subgroup Γ) (iN : Inertia K ≃* N)
      (σ : Γ →* RingAut (GeometricClosure K)) (k : Γ →* RingAut K) (δ : Γ →* D.datum.Aut),
    (∀ i z, σ (iN i).val z = i z) → (∀ i, δ (iN i).val = 1) →
    (∀ γ₁, TameBaseCompatible (k γ₁).toRingHom (σ γ₁).toRingHom) →
    (∀ γ₁ f, PowerSeries.map (k γ₁).toRingHom (a f) =
      a (invariantTransport K D.datum (δ γ₁)
        (@invariantScalarMap K K _ _ (k γ₁).toRingHom.toAlgebra _ _ _ _ _ D.datum f))) →
    let p := fun m => x (toralLinear K m)
    ∃! A : Γ →* D.datum.Aut,
      (∀ γ₁, A γ₁ * (δ γ₁)⁻¹ ∈ D.datum.weylGroup ∧
        ∀ m, σ γ₁ (p m) = p ((A γ₁).weightMap m)) ∧
      (∀ i, A (iN i).val = (cameralMonodromy D.datum x h i).val) ∧
      (∀ [TopologicalSpace Γ], IsLocallyConstant ⇑δ →
        (∀ m, IsLocallyConstant (fun γ₁ => σ γ₁ (p m))) → IsLocallyConstant ⇑A) ∧
      ∀ (w : D.datum.weylGroup) (γ₁ : Γ) (B : D.datum.Aut),
        (B * (δ γ₁)⁻¹ ∈ D.datum.weylGroup ∧
          ∀ m, σ γ₁ (p (w • m)) = p (w • B.weightMap m)) ↔ B = w.val⁻¹ * A γ₁ * w.val

set_option maxHeartbeats 2400000 in
/-- The geometric component sequence, connected Néron quotient, dual groups
and transport for the actual pullback of the regular centralizer. -/
def GeometricPicardStatement : Prop :=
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
      ∀ x, IsCameralLift c x → ∃ h : HasFreeOrbit (LaurentSeries K) (toralAction K D.datum) x,
        (∀ x', IsCameralLift c x' → ∃! w, x.comp (toralAction K D.datum w) = x') ∧
        HasArcMonodromy.{u,q} D c x h ∧ CameralDualResult.{u,u,q,z} D c x h H j hj

end Langlands.Ngo.Local

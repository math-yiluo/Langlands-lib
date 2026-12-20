import Langlands.Ngo.Local.CameralLoopQuotient
import Langlands.Ngo.Local.CameralNaturality
import Langlands.Ngo.Local.RootDifferential
import Langlands.GroupScheme.Loop.NormalizedComponentSequence
import Langlands.GroupScheme.TorsorTwistProof

/-! # Geometric component sequence at a cameral lift -/

noncomputable section
universe u v g

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.GroupScheme Langlands.GroupScheme.Loop

namespace Langlands.Ngo.Local

open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum
open CommutativeAlgebra.NormalizedCover FppfTorsor

set_option maxHeartbeats 2000000 in
/-- The generic quotient with its coordinate formula computes the geometric
component sequence and the connected Néron quotient. The branch also gives
centre and transport formulas for the same monodromy. -/
def CameralComponentResult {K : Type u} [Field K] [IsAlgClosed K] (D : BasedDatum.{v,u,u})
    (a : toralInvariants K D.datum →ₐ[K] PowerSeries K)
    [Module.Finite (PowerSeries K) (cameralAlgebra a)]
    (x : toralAlgebra K D.X →ₐ[K] GeometricClosure K)
    (h : HasFreeOrbit (LaurentSeries K) (toralAction K D.datum) x)
    (G : CommGroupScheme (Spec (CommRingCat.of (PowerSeries K))))
    [IsAffine G.toGrp.X.left] [Smooth G.toGrp.X.hom]
    (j : affinePointFunctor G.toGrp ⟶ FixedWeil.pointFunctor (cameralAction a) (characterAction D.datum))
    (hj : IsIso (Functor.whiskerLeft (AffineWeil.restrictScalars (PowerSeries K) (LaurentSeries K)) j)) :
    Prop :=
  let π := cameralMonodromy D.datum x h
  let rank := Module.finrank (LaurentSeries K) (LaurentSeries K ⊗[PowerSeries K] cameralAlgebra a)
  letI : Algebra (PowerSeries K) (monodromyField π) := inferInstance
  letI : IsScalarTower (PowerSeries K) (LaurentSeries K) (monodromyField π) := inferInstance
  letI := discResidue K
  ∃ (r : normalizedCameral a →ₐ[PowerSeries K] branchIntegers π)
    (s : branchIntegers π →ₐ[PowerSeries K] K), IsCameralBranch a x h r ∧
  ∃ hs : ∀ w ∈ π.range, ∀ b, s (r (normalizedAction a w b)) = s (r b),
  let y := genericBranch (C := cameralAlgebra a) (F := LaurentSeries K) (L := monodromyField π) r
  let ρ := cameralAction a
  let τ := characterAction D.datum
  let b := r.comp (normalizationMap a)
  let hb : ∀ w ∈ π.range, ∀ z, s (b (ρ w z)) = s (b z) := fun w hw z =>
    (congrArg (fun t => s (r t)) (normalizedAction_map a w z).symm).trans
      (hs w hw (normalizationMap a z))
  ∃ _ : FiniteDimensional (LaurentSeries K) (monodromyField π),
  ∃ _ : IsGalois (LaurentSeries K) (monodromyField π),
  let θ := branchGalois π
  rank = Nat.card D.datum.weylGroup ∧
  Function.Injective (fun w => y.comp (genericAction (LaurentSeries K) ρ w)) ∧
  Function.Surjective θ ∧ (∀ i z, θ i (y z) = y (genericAction (LaurentSeries K) ρ (π i) z)) ∧
  CameralCentreFormula D θ π ρ y b s hb ∧ CameralRelabelling D θ π ρ y b s ∧
  CameralFrobenius.{u,v,_,_,g} D θ π ρ y ∧
  ∃ f : FixedWeil.points ρ τ (CommAlgCat.of (CommRingCat.of (PowerSeries K)) (LaurentSeries K)) →*
      Multiplicative (cocharacterRep D π).Coinvariants,
    (∀ p, HasCameralClass D θ π (weilGenericEval ρ τ y p) (f p)) ∧
    Function.Bijective (weilLoop j) ∧
    HasNormalizedComponents twistedTorsorStatement ρ τ G j hj (f.comp (weilLoop j))

set_option maxHeartbeats 1500000 in
/-- Every lift of a generically regular arc computes the components of the
geometric local Picard functors for the pullback of the cameral root group. -/
def CameralComponentsStatement : Prop :=
  ∀ {K : Type u} [Field K] [IsAlgClosed K] (D : BasedDatum.{v,u,u}), GoodCharacteristic K D.base →
    ∀ (a : toralInvariants K D.datum →ₐ[K] PowerSeries K), a (rootDiscriminant K D.datum) ≠ 0 →
    ∀ (J : CommGroupScheme (Spec (CommRingCat.of (toralInvariants K D.datum))))
      [IsAffine J.toGrp.X.left] [Smooth J.toGrp.X.hom]
      (e : affinePointFunctor J.toGrp ≅ Cameral.rootFunctor K D.datum),
    let G := arcGroup a J
    let j := arcRootComparison a e
    ∃ (_ : Module.Finite (PowerSeries K) (cameralAlgebra a))
      (_ : IsAffine G.toGrp.X.left) (_ : Smooth G.toGrp.X.hom)
      (hj : IsIso (Functor.whiskerLeft (AffineWeil.restrictScalars (PowerSeries K) (LaurentSeries K)) j)),
      (∃ x, IsCameralLift a x) ∧
      ∀ x, IsCameralLift a x → ∃ h : HasFreeOrbit (LaurentSeries K) (toralAction K D.datum) x,
        (∀ x', IsCameralLift a x' → ∃! w, x.comp (toralAction K D.datum w) = x') ∧
        CameralComponentResult.{u,v,g} D a x h G j hj

end Langlands.Ngo.Local

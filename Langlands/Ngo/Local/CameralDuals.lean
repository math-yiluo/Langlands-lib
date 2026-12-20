import Langlands.Ngo.Local.CameralComponents
import Langlands.Ngo.Local.ComponentDualSequence
import Langlands.Ngo.Local.ArithmeticAction

/-! # Geometric component groups, their duals and transport at a cameral lift -/

noncomputable section
universe u v q z

open CategoryTheory _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj TensorProduct Langlands.GroupScheme.HenselianComponents
open Langlands.GroupScheme Langlands.GroupScheme.Loop Langlands.GroupScheme.IdentityComponent

namespace Langlands.Ngo.Local

open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum
open CommutativeAlgebra.NormalizedCover FppfTorsor IntegralModel

set_option maxHeartbeats 1800000 in
/-- The normalized model, including its connected quotient, and both duals
for the class map on the given cameral branch. -/
def NormalizedPicardDuals {K : Type u} [Field K] [IsAlgClosed K] (D : BasedDatum.{v,u,u})
    (π : Inertia K →* D.datum.weylGroup)
    [FiniteDimensional (LaurentSeries K) (monodromyField π)]
    [IsGalois (LaurentSeries K) (monodromyField π)]
    {C : Type u} [CommRing C] [Algebra (PowerSeries K) C] [Module.Finite (PowerSeries K) C]
    (ρ : D.datum.weylGroup →* (C →ₐ[PowerSeries K] C))
    (y : LaurentSeries K ⊗[PowerSeries K] C →ₐ[LaurentSeries K] monodromyField π)
    (G : CommGroupScheme (Spec (CommRingCat.of (PowerSeries K))))
    [IsAffine G.toGrp.X.left] [Smooth G.toGrp.X.hom]
    (j : affinePointFunctor G.toGrp ⟶ FixedWeil.pointFunctor ρ (characterAction D.datum))
    (hj : IsIso (Functor.whiskerLeft (AffineWeil.restrictScalars (PowerSeries K) (LaurentSeries K)) j))
    (a : FixedWeil.points ρ (characterAction D.datum)
      (CommAlgCat.of (CommRingCat.of (PowerSeries K)) (LaurentSeries K)) →*
      Multiplicative (cocharacterRep D π).Coinvariants) : Prop :=
  let τ := characterAction D.datum
  let v := a.comp (weilLoop j)
  let T := (baseChange (Spec.algebraMap (PowerSeries K) (LaurentSeries K))).obj G.toGrp
  haveI : IsAffine T.X.left := by
    change IsAffine (Limits.pullback G.toGrp.X.hom (Spec.algebraMap (PowerSeries K) (LaurentSeries K)))
    infer_instance
  haveI : IsAffineHom G.toGrp.X.hom := isAffineHom_of_isAffine _
  ConnectedSpace T.X.left ∧ Function.Surjective v ∧
  ∃ (hg : Function.Bijective (generic (PowerSeries K) (LaurentSeries K) C))
    (H : CommGroupScheme (Spec (CommRingCat.of (PowerSeries K))))
    (_ : IsAffine H.toGrp.X.left) (_ : Smooth H.toGrp.X.hom)
    (d : affinePointFunctor H.toGrp ≅ FixedWeil.pointFunctor (action (LaurentSeries K) ρ) τ),
    let M := normalizedModel (LaurentSeries K) ρ τ j d hg hj
    let f := AffinePointComparison.map (normalizedComparison (LaurentSeries K) ρ τ j d)
    haveI : IsAffineHom H.toGrp.X.hom := isAffineHom_of_isAffine _
    M.IsFiniteTypeNeron ∧ M.HasGreatestBoundedPoints ∧
      (baseChange (Spec.algebraMap (PowerSeries K) (LaurentSeries K))).map f ≫ M.genericIso.hom = 𝟙 T ∧
      (∃ P : IndSchemePresentation (k := CommRingCat.of K) (grassmannian H.toGrp),
        P.FiniteType ∧ @DiscreteTopology _ P.geometricTopology) ∧
      HasPicardDualSequence.{u,v,_,_,z} D (branchGalois π) π ρ y twistedTorsorStatement f (weilLoop j) a

set_option maxHeartbeats 2400000 in
/-- A branch for this lift computes the geometric sequence, its duals and
transport using one class map on the generic fixed Weil group. -/
def CameralDualResult {K : Type u} [Field K] [IsAlgClosed K] (D : BasedDatum.{v,u,u})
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
  CameralFrobenius.{u,v,_,_,q} D θ π ρ y ∧
  ∃ f : FixedWeil.points ρ τ (CommAlgCat.of (CommRingCat.of (PowerSeries K)) (LaurentSeries K)) →*
      Multiplicative (cocharacterRep D π).Coinvariants,
    (∀ p, HasCameralClass D θ π (weilGenericEval ρ τ y p) (f p)) ∧
    Function.Bijective (weilLoop j) ∧
    NormalizedPicardDuals.{u,v,z} D π ρ y G j hj f ∧
    haveI : IsAffineHom G.toGrp.X.hom := isAffineHom_of_isAffine _
    HasPicardTransport.{u,v,q,z} D π ρ y twistedTorsorStatement G.toGrp (weilLoop j)

set_option maxHeartbeats 1800000 in
/-- Compatible central sections upgrade the cameral component computation
to one with the full dual and arithmetic conclusions. -/
def CameralDualsStatement : Prop :=
  ∀ {K : Type u} [Field K] [IsAlgClosed K] (D : BasedDatum.{v,u,u})
    (a : toralInvariants K D.datum →ₐ[K] PowerSeries K)
    [Module.Finite (PowerSeries K) (cameralAlgebra a)]
    (x : toralAlgebra K D.X →ₐ[K] GeometricClosure K)
    (h : HasFreeOrbit (LaurentSeries K) (toralAction K D.datum) x)
    (G : CommGroupScheme (Spec (CommRingCat.of (PowerSeries K))))
    [IsAffine G.toGrp.X.left] [Smooth G.toGrp.X.hom]
    (j : affinePointFunctor G.toGrp ⟶ FixedWeil.pointFunctor (cameralAction a) (characterAction D.datum))
    (hj : IsIso (Functor.whiskerLeft (AffineWeil.restrictScalars (PowerSeries K) (LaurentSeries K)) j)),
    CameralComponentResult.{u,v,q} D a x h G j hj →
    letI := discResidue K
    let F := CommAlgCat.of (CommRingCat.of (PowerSeries K)) (LaurentSeries K)
    ∀ (sec : (Multiplicative (D.X ⧸ Q D) →* Kˣ) → rationalPoints G.toGrp),
    Function.Surjective (reductionComponent K G.toGrp ∘ sec) →
    (∀ ψ, weilLoop j (sectionLoop G.toGrp (sec ψ)) = weilCentre D (cameralAction a) F
      ((Units.map (algebraMap K (LaurentSeries K)).toMonoidHom).comp ψ)) →
    CameralDualResult.{u,v,q,z} D a x h G j hj

end Langlands.Ngo.Local

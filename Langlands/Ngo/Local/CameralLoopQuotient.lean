import Langlands.Ngo.Local.CameralCentre
import Langlands.Ngo.Local.CameralTransport
import Langlands.GroupScheme.Loop.NormalizedLoops

/-! # The cameral quotient on geometric loops -/

noncomputable section
universe u v

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.Loop
open scoped Langlands.GroupScheme.HenselianComponents

namespace Langlands.Ngo.Local

open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum
open GroupScheme.IntegralModel

set_option maxHeartbeats 1800000 in
/-- On the branch of a cameral lift, the quotient with the tame coordinate
formula is surjective on geometric loops. Its kernel is exactly the inverse
image of the sections with neutral reduction in the normalized model. -/
def CameralLoopQuotientStatement : Prop :=
  ∀ {K : Type u} [Field K] [IsAlgClosed K] (D : BasedDatum.{v,u,u}), GoodCharacteristic K D.base →
    ∀ (a : toralInvariants K D.datum →ₐ[K] PowerSeries K)
      [Module.Finite (PowerSeries K) (cameralAlgebra a)], a (rootDiscriminant K D.datum) ≠ 0 →
    ∀ (x : toralAlgebra K D.X →ₐ[K] GeometricClosure K), IsCameralLift a x →
    ∀ h : HasFreeOrbit (LaurentSeries K) (toralAction K D.datum) x,
    let π := cameralMonodromy D.datum x h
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
    CameralCentreFormula D (branchGalois π) π ρ y b s hb ∧
    ∃ f : FixedWeil.points ρ τ (CommAlgCat.of (CommRingCat.of (PowerSeries K)) (LaurentSeries K)) →*
        Multiplicative (cocharacterRep D π).Coinvariants,
    (∀ p, HasCameralClass D (branchGalois π) π (weilGenericEval ρ τ y p) (f p)) ∧
    ∀ (G : GroupScheme (Spec (CommRingCat.of (PowerSeries K)))) [IsAffine G.X.left]
      (j : G.affinePointFunctor ⟶ FixedWeil.pointFunctor ρ τ),
    IsIso (Functor.whiskerLeft (AffineWeil.restrictScalars (PowerSeries K) (LaurentSeries K)) j) →
    let v := f.comp (weilLoop j)
    Function.Bijective (weilLoop j) ∧ Function.Surjective v ∧
    ∀ (H : GroupScheme (Spec (CommRingCat.of (PowerSeries K)))) [IsAffine H.X.left]
      [Smooth H.X.hom] [IsAffineHom H.X.hom]
      (d : H.affinePointFunctor ≅ FixedWeil.pointFunctor (normalizedAction a) τ),
    let g := AffinePointComparison.map (normalizedComparison (LaurentSeries K) ρ τ j d)
    ∀ u, v u = 1 ↔ ∃ z, targetLoop g u = sectionLoop H z ∧ reductionComponent K H z = 1

end Langlands.Ngo.Local

import Langlands.Ngo.OrdinaryCosetMass

/-! # Integral rational orbits for the completed Lie cosets -/


noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open CategoryTheory AlgebraicGeometry MeasureTheory Topology MulAction
open Langlands.GroupScheme Langlands.GroupScheme.Lie
open Langlands.GroupScheme.GaloisPointComparison Langlands.GroupScheme.GaloisCocycle
open Langlands.GroupScheme.ActionStabilizer Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Ngo
open Nonstandard Nonstandard.ReductiveLieOrbit Endoscopy.LocalDuality
open Counting TwistedCoset GroupoidCardinality Endoscopy.StableOrbit
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion BaseChange.Unitary
open GroupTheory Endoscopy.Weighted Endoscopy.TwistedConjugacy
universe u

attribute [local instance] fieldL algebraL galoisL closedL topL ringL t2L RelativeVector.affine

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] {J : CommGroupScheme (Spec (.of k))}
  (d : ReductiveLieOrbit J)

/-- Orbit under the integral points of the ambient model, on Lie sections over the ground field. -/
def Nonstandard.ReductiveLieOrbit.integralOrbit (z : Over.mk (𝟙 (Spec (.of k))) ⟶ d.lie.X) :
    Set (Over.mk (𝟙 (Spec (.of k))) ⟶ d.lie.X) :=
  {w | ∃ g ∈ d.model.integralPoints, d.lie.adjointAction.act g z = w}

/-- Integral orbits represented by integral rational points of the stable orbit. -/
def Nonstandard.ReductiveLieOrbit.integralOrbits : Set (Set (Over.mk (𝟙 (Spec (.of k))) ⟶ d.lie.X)) :=
  letI := actionOnSections d.L d.lie.adjointAction
  {S | ∃ z ∈ d.model.integralLiePoints d.integralLie d.lie,
    (fixedSection d.L z).val ∈ orbit (d.G.affinePoints (CommAlgCat.of k d.L))
      (fixedSection d.L d.point).val ∧ S = d.integralOrbit z}

set_option maxHeartbeats 3800000 in
/-- Identify the twisted skeleton with integral rational orbits. For a Lang-adjusted
representative the corresponding orbit contains the point given by inverse translation. -/
def CompletedIntegralOrbitsStatement : Prop :=
  ∀ (k : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (Fr : Gal(SeparableClosure k/k)),
    LocalGalois.SepClosed.absoluteResidueHom k (SeparableClosure k) Fr =
      Galois.FiniteField.geometricFrobenius 𝓀[k] →
    let L := CompletedField k
    let ρ := completedFieldAut k (Fr.restrictNormal (inertiaFixedField k))
    ∀ (hρ : ∀ z : L, ρ z ∈ Set.range (algebraMap ↥𝒪[L] L) ↔ z ∈ Set.range (algebraMap ↥𝒪[L] L))
        (J : CommGroupScheme (Spec (.of k))) [IsAffine J.X.left] [LocallyOfFiniteType J.X.hom]
        (_hJ : IsTorus J.toGrp) (d : ReductiveLieOrbit J) (𝓙 : IntegralModel ↥𝒪[k] k J.toGrp)
        [Smooth d.model.group.X.hom] [ConnectedSpace (integralSpecialFibre k d.model.group).X.left]
        [Smooth 𝓙.group.X.hom] [ConnectedSpace (integralSpecialFibre k 𝓙.group).X.left]
        (A : CosetFibre d 𝓙 L ρ hρ),
        let H := d.G.affinePoints (CommAlgCat.of k L)
        let σ := d.G.affinePointAut ρ
        letI := actionOnSections L d.lie.adjointAction
        letI := A.action
        let y := (fixedSection L d.point).val
        let c := (baseChangeCoeffEquiv k L J.toGrp).trans
          (coefficientStabilizerEquiv L d.lie.adjointAction d.point d.centralizer)
        ∃ e : Skeleton A.twists ≃ ↥d.integralOrbits,
          ∀ (z : A.twists) (j : rationalPoints (baseChanged k L J.toGrp)) (g : H),
            picardClass 𝓙 L j = z.back.twist → z.back.point.val = QuotientGroup.mk g →
            (c j).val * σ g = g →
            ∃ w ∈ (e (toSkeleton z)).val, (fixedSection L w).val = g⁻¹ • y

end Langlands.Ngo

import Langlands.Ngo.KappaPicardMass
import Langlands.Ngo.Counting.CompletedOrbitClass
import Langlands.Ngo.Counting.CompletedLang

/-! # Local Lie mass from the completed affine Springer presentation -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory Topology MulAction
open Langlands.GroupScheme Langlands.GroupScheme.Lie
open Langlands.GroupScheme.GaloisPointComparison Langlands.GroupScheme.GaloisCocycle
open Langlands.GroupScheme.ActionStabilizer Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Ngo
open Nonstandard Nonstandard.ReductiveLieOrbit Endoscopy.LocalDuality
open Counting TwistedCoset GroupoidCardinality Endoscopy.StableOrbit
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion BaseChange.Unitary
open GroupTheory

universe u v

attribute [local instance] fieldL algebraL galoisL closedL topL ringL t2L RelativeVector.affine

set_option maxHeartbeats 2500000 in
/-- From a completed Lie lattice test and an equivariant presentation of the
Springer locus, compute the stable mass and, for matching characters on twist
classes, the weighted mass. Both use the original stabilizer measure. -/
def CompletedLieMassStatement : Prop :=
  ∀ (k : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (Fr : Gal(SeparableClosure k/k)),
    LocalGalois.SepClosed.absoluteResidueHom k (SeparableClosure k) Fr =
      Galois.FiniteField.geometricFrobenius 𝓀[k] →
    let L := CompletedField k
    let ρ := completedFieldAut k (Fr.restrictNormal (inertiaFixedField k))
    ∃ hρ : ∀ z : L, ρ z ∈ Set.range (algebraMap ↥𝒪[L] L) ↔ z ∈ Set.range (algebraMap ↥𝒪[L] L),
      ∀ (J : CommGroupScheme (Spec (.of k))) [IsAffine J.X.left] [LocallyOfFiniteType J.X.hom]
        (_hJ : IsTorus J.toGrp) (d : ReductiveLieOrbit J) (𝓙 : IntegralModel ↥𝒪[k] k J.toGrp)
        [Smooth d.model.group.X.hom] [ConnectedSpace (integralSpecialFibre k d.model.group).X.left]
        [Smooth 𝓙.group.X.hom] [ConnectedSpace (integralSpecialFibre k 𝓙.group).X.left],
        let H := d.G.affinePoints (CommAlgCat.of k L)
        let σ := d.G.affinePointAut ρ
        let U := (d.model.baseChangeValued L).integralPoints.map (baseChangeCoeffEquiv k L d.G).toMonoidHom
        letI := actionOnSections L d.lie.adjointAction
        let y := (fixedSection L d.point).val
        let c := (baseChangeCoeffEquiv k L J.toGrp).trans
          (coefficientStabilizerEquiv L d.lie.adjointAction d.point d.centralizer)
        let s := picardAut 𝓙 L ρ hρ
        ∀ (V : Set (cover k L ⟶ d.lie.X)),
          (∀ g ∈ U, ∀ z ∈ V, g • z ∈ V) →
          (∀ z, (fixedSection L z).val ∈ V ↔ z ∈ d.model.integralLiePoints d.integralLie d.lie) →
          ∀ (M : Type v) [MulAction (PicardPoints 𝓙 L) M] (τ : M ≃ M)
            (hτ : ∀ a m, τ (a • m) = s a • τ m) [Finite (Skeleton (TwistedGroupoid s τ hτ))]
            (D : M ≃ ↥(locus U y V)),
            (∀ m (g : H), (D m).val = QuotientGroup.mk g → (D (τ m)).val = QuotientGroup.mk (σ g)) →
            (∀ a m, (D (picardClass 𝓙 L a • m)).val = (c a).val • (D m).val) →
            ∃ h : GroupoidCardinality.IsFinite (TwistedGroupoid s τ hτ),
              letI : TopologicalSpace (rationalPoints J.toGrp) := rationalPointTopology k J.X
              letI : MeasurableSpace (rationalPoints J.toGrp) := borel _
              ∀ (dt : pointMeasure J) [dt.IsHaarMeasure],
                let vol := (dt.real (𝓙.integralPoints : Set (rationalPoints J.toGrp)) : ℂ)
                stableCard h = vol * d.orbital dt ∧
                ∀ (e : TorusH1 k d.L J ≃* CommGroup.torsion (TwistCoinvariants s)),
                  AgreesOnTransporters k d.L L ρ J s (picardClass 𝓙 L) e →
                  ∀ (χ : TorusH1 k d.L J →* ℂˣ) (ω : PicardPoints 𝓙 L →* ℂˣ)
                    (hω : ∀ a, ω (s a) = ω a),
                    (∀ z a, (e z).val = GroupTheory.twistClass s a → χ z = ω a) →
                    weightedCard h (twistWeight s τ hτ ω hω) = vol * kappaLieIntegral d dt χ

end Langlands.Ngo

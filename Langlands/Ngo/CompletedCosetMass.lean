import Langlands.Ngo.CompletedWeightedMass
import Langlands.Ngo.Counting.LieCosetAction

/-! # Completed local masses on the integral Lie cosets -/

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

open Endoscopy.Weighted Endoscopy.TwistedConjugacy
universe u

attribute [local instance] fieldL algebraL galoisL closedL topL ringL t2L RelativeVector.affine

set_option maxHeartbeats 4100000 in
/-- On the actual completed Lie cosets with integral centralizer conjugates,
construct both actions and compute the stable and weighted counts when the twisted
isomorphism classes are finite. -/
def CompletedCosetMassStatement : Prop :=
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
        let Y := torusAction k (SeparableClosure k) J
        let V := lieIntegralTest d.model d.integralLie d.lie L
        (∀ g : H, g⁻¹ • y ∈ V → ∀ j ∈ (𝓙.baseChangeValued L).integralPoints,
          g⁻¹ * (c j).val * g ∈ U) →
        let X := ↥(locus U y V)
        ∃ (a : MulAction (PicardPoints 𝓙 L) X) (τ : X ≃ X),
          letI := a
          ∃ hτ : ∀ p m, τ (p • m) = s p • τ m,
            (∀ (m : X) (g : H), m.val = QuotientGroup.mk g → (τ m).val = QuotientGroup.mk (σ g)) ∧
            (∀ j (m : X), (picardClass 𝓙 L j • m).val = (c j).val • m.val) ∧
            ∃ C : TwistCoinvariants s ≃* Multiplicative Y.Coinvariants,
              Nonempty (d.L ≃ₐ[k] SeparableClosure k) ∧
              ∀ e : d.L ≃ₐ[k] SeparableClosure k,
              ∃ r : TorusH1 k d.L J ≃* TorusH1 k (SeparableClosure k) J,
                CarriesOrbitCocycles e J r ∧
                (∀ χ, ∃ ξ, IsTransportedParameter k d.L J r χ ξ) ∧
                ∀ [Finite (Skeleton (TwistedGroupoid s τ hτ))],
                ∃ h : GroupoidCardinality.IsFinite (TwistedGroupoid s τ hτ),
                  letI : TopologicalSpace (rationalPoints J.toGrp) := rationalPointTopology k J.X
                  letI : MeasurableSpace (rationalPoints J.toGrp) := borel _
                  ∀ (dt : pointMeasure J) [dt.IsHaarMeasure],
                    let vol := (dt.real (𝓙.integralPoints : Set (rationalPoints J.toGrp)) : ℂ)
                    stableCard h = vol * d.orbital dt ∧
                    ∀ χ ξ, IsTransportedParameter k d.L J r χ ξ →
                      let f := (onCoinvariants Y ξ⁻¹).comp C.toMonoidHom
                      let ω := f.comp (GroupTheory.twistClass s)
                      weightedCard h (twistWeight s τ hτ ω (fun a =>
                        congrArg f (Counting.twistClass_apply s a))) = vol * kappaLieIntegral d dt χ

end Langlands.Ngo

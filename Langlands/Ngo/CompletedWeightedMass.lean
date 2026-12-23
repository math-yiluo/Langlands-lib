import Langlands.Ngo.CompletedLieMass
import Langlands.Ngo.Counting.LoopNormProof

/-! # Weighted local mass with transported cup characters -/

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
universe u v

attribute [local instance] fieldL algebraL galoisL closedL topL ringL t2L RelativeVector.affine

/-- The cohomology map carries each cocycle by transport of coefficients. -/
def CarriesOrbitCocycles {k K K' : Type u} [Field k] [Field K] [Field K']
    [Algebra k K] [Algebra k K'] (e : K ≃ₐ[k] K') (J : CommGroupScheme (Spec (.of k)))
    (r : TorusH1 k K J ≃* TorusH1 k K' J) : Prop :=
  ∀ (z : Cocycle Gal(K/k) (affinePoints J.toGrp (CommAlgCat.of k K)))
    (hz : IsLocallyConstant z.val),
    ∃ (z' : Cocycle Gal(K'/k) (affinePoints J.toGrp (CommAlgCat.of k K')))
      (hz' : IsLocallyConstant z'.val),
      (∀ σ, z'.val (e.autCongr σ) = affinePointMap J.toGrp (CommAlgCat.ofHom e.toAlgHom) (z.val σ)) ∧
      r (lcClass z hz) = lcClass z' hz'

/-- Evaluation of the parameter by the cup pairing after field change. -/
def IsTransportedParameter (k K : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] [Field K] [Algebra k K]
    (J : CommGroupScheme (Spec (.of k))) (r : TorusH1 k K J ≃* TorusH1 k (SeparableClosure k) J)
    (χ : TorusH1 k K J →* ℂˣ) (ξ : fixedDual (torusAction k (SeparableClosure k) J)) : Prop :=
  ∀ z v, χ z = v ↔ HasTorusValue k (SeparableClosure k) J ξ (r z) v

set_option maxHeartbeats 3100000 in
/-- For any choice of separable closure coordinates, every character admits
an inverse-parameter Picard weight and each such parameter gives the mass formula. -/
def CompletedWeightedMassStatement : Prop :=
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
        ∃ C : TwistCoinvariants s ≃* Multiplicative Y.Coinvariants,
          ∀ e : d.L ≃ₐ[k] SeparableClosure k,
          ∃ r : TorusH1 k d.L J ≃* TorusH1 k (SeparableClosure k) J,
            CarriesOrbitCocycles e J r ∧
            (∀ χ, ∃ ξ, IsTransportedParameter k d.L J r χ ξ) ∧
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
                    ∀ χ ξ, IsTransportedParameter k d.L J r χ ξ →
                      let f := (onCoinvariants Y ξ⁻¹).comp C.toMonoidHom
                      let ω := f.comp (GroupTheory.twistClass s)
                      weightedCard h (twistWeight s τ hτ ω (fun a =>
                        congrArg f (Counting.twistClass_apply s a))) = vol * kappaLieIntegral d dt χ

end Langlands.Ngo

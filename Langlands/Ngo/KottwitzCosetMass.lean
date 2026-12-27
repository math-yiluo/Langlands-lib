import Langlands.Ngo.OrdinaryCosetMass
import Langlands.Ngo.Counting.CompletedTorusWeights

/-! # The local mass formula with Kottwitz coordinates on Lie cosets -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.GroupScheme.GaloisCocycle Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Ngo
open Nonstandard Nonstandard.ReductiveLieOrbit Counting GroupTheory GroupoidCardinality
open Endoscopy.LocalDuality Endoscopy.Weighted Endoscopy.TwistedConjugacy _root_.Representation
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion BaseChange.Unitary
universe u
attribute [local instance] fieldL algebraL galoisL closedL topL ringL t2L

namespace CosetFibre
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {J : CommGroupScheme (Spec (.of F))} {d : ReductiveLieOrbit J}
  {M : IntegralModel ↥𝒪[F] F J.toGrp}
local notation "Y" => torusAction F (SeparableClosure F) J

/-- Change only the coordinates on coinvariants, preserving the twisted groupoid. -/
def withCoordinates {L : Type u} [Field L] [ValuativeRel L] [Algebra F L] [ValuativeExtension F L]
    {ρ : L ≃ₐ[F] L} {hρ : ∀ z, ρ z ∈ Set.range (algebraMap ↥𝒪[L] L) ↔
      z ∈ Set.range (algebraMap ↥𝒪[L] L)} (A : CosetFibre d M L ρ hρ)
    (C : TwistCoinvariants (picardAut M L ρ hρ) ≃* Multiplicative (Y).Coinvariants) :
    CosetFibre d M L ρ hρ := { A with coordinates := C }

local notation "L" => CompletedField F
local notation "I" => separableInertia F

/-- The coordinates come from the neutral projection to a bounded torus
model with the Kottwitz formula on unramified points. -/
def HasKottwitzCoordinates {ρ : L ≃ₐ[F] L} {hρ : ∀ z, ρ z ∈ Set.range (algebraMap ↥𝒪[L] L) ↔
    z ∈ Set.range (algebraMap ↥𝒪[L] L)} (A : CosetFibre d M L ρ hρ)
    (hJ : IsTorus J.toGrp) [GeometricallyConnected M.group.X.hom] (hM : M.IsSmooth) : Prop :=
  ∃ (j : fixedGroup I (affinePoints J.toGrp (CommAlgCat.of F (SeparableClosure F))) →*
        rationalPoints (baseChanged F L J.toGrp))
    (D : IntegralModel.BoundedTorusModel J)
    (e : PicardPoints D.neutral L ≃* Multiplicative (Coinvariants ((Y).comp (I).subtype))),
    let q := e.toMonoidHom.comp (neutralProjection M D hM L)
    IsCompletedPointMap F J.toGrp j ∧ IsKottwitzComponentMap F J hJ j (picardClass M L) q ∧
    ∀ p x, q p = Multiplicative.ofAdd (Coinvariants.mk ((Y).comp (I).subtype) x) →
      A.coordinates (twistClass (picardAut M L ρ hρ) p) = Multiplicative.ofAdd (Coinvariants.mk Y x)

end CosetFibre

/-- On a given finite completed fibre choose Kottwitz coordinates that
compute the weighted orbital integral for every transported parameter. -/
def KottwitzCosetMassStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (Fr : Gal(SeparableClosure F/F)),
    LocalGalois.SepClosed.absoluteResidueHom F (SeparableClosure F) Fr =
      Galois.FiniteField.geometricFrobenius 𝓀[F] →
    let L := CompletedField F
    let ρ := completedFieldAut F (Fr.restrictNormal (inertiaFixedField F))
    ∀ {J : CommGroupScheme (Spec (.of F))} [IsAffine J.X.left] [LocallyOfFiniteType J.X.hom]
      (hJ : IsTorus J.toGrp) {d : ReductiveLieOrbit J} {M : IntegralModel ↥𝒪[F] F J.toGrp}
      [Smooth d.model.group.X.hom] [ConnectedSpace (integralSpecialFibre F d.model.group).X.left]
      [GeometricallyConnected M.group.X.hom] (hM : M.IsSmooth)
      {hρ : ∀ z, ρ z ∈ Set.range (algebraMap ↥𝒪[L] L) ↔ z ∈ Set.range (algebraMap ↥𝒪[L] L)}
      (A : CosetFibre d M L ρ hρ) (h : GroupoidCardinality.IsFinite A.twists),
    ∃ C, (A.withCoordinates C).HasKottwitzCoordinates hJ hM ∧
      ∀ (e : d.L ≃ₐ[F] SeparableClosure F),
      ∃ r : TorusH1 F d.L J ≃* TorusH1 F (SeparableClosure F) J,
        CarriesOrbitCocycles e J r ∧
        letI : TopologicalSpace (rationalPoints J.toGrp) := rationalPointTopology F J.X
        letI : MeasurableSpace (rationalPoints J.toGrp) := borel _
        ∀ (dt : pointMeasure J) [dt.IsHaarMeasure],
          let vol := (dt.real (M.integralPoints : Set (rationalPoints J.toGrp)) : ℂ)
          stableCard h = vol * d.orbital dt ∧
          ∀ χ ξ, IsTransportedParameter F d.L J r χ ξ →
            (A.withCoordinates C).weighted h ξ = vol * kappaLieIntegral d dt χ

end Langlands.Ngo

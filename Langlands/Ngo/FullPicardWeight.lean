import Langlands.Ngo.FullPicardMass

/-! # Descent of the inverse parameter to the full local Picard group -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison Langlands.BruhatTits.IntegralModels
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Ngo
open Nonstandard Counting GroupTheory GroupoidCardinality Endoscopy.LocalDuality
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion BaseChange.Unitary
universe u

namespace CosetFibre
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {J : CommGroupScheme (Spec (.of F))} {d : ReductiveLieOrbit J}
  {M : IntegralModel ↥𝒪[F] F J.toGrp}
  {L : Type u} [Field L] [ValuativeRel L] [Algebra F L] [ValuativeExtension F L]
  {ρ : L ≃ₐ[F] L} {hρ : ∀ z, ρ z ∈ Set.range (algebraMap ↥𝒪[L] L) ↔
    z ∈ Set.range (algebraMap ↥𝒪[L] L)} (A : CosetFibre d M L ρ hρ)
  (N : IntegralModel ↥𝒪[F] F J.toGrp)
local notation "s" => picardAut M L ρ hρ
local notation "t" => picardAut N L ρ hρ
local notation "Y" => torusAction F (SeparableClosure F) J

/-- Evaluate the inverse dual parameter on loop points before passing to the
full integral model. -/
def loopCharacter (ξ : fixedDual Y) : rationalPoints (baseChanged F L J.toGrp) →* ℂˣ :=
  ((onCoinvariants Y ξ⁻¹).comp A.coordinates.toMonoidHom).comp
    ((GroupTheory.twistClass s).comp (picardClass M L))

/-- The inverse parameter kills all integral points of the larger model. -/
def TrivialOnModel (ξ : fixedDual Y) : Prop :=
  ∀ j ∈ (N.baseChangeValued L).integralPoints, A.loopCharacter ξ j = 1

/-- A character on all full coinvariants agrees with the given weight on
every loop representative. -/
def DescendsTo (ξ : fixedDual Y) (χ : TwistCoinvariants t →* ℂˣ) : Prop :=
  ∀ j, χ (twistClass t (picardClass N L j)) = A.loopCharacter ξ j

/-- The full action on the same Lie cosets and its finite twisted groupoid. -/
structure FullFibre where
  action : MulAction (PicardPoints N L) (LieCosets d L)
  laws : CosetLaws d N L ρ action A.frob
  compatible : letI := action
               ∀ (p : PicardPoints N L) (m : LieCosets d L), A.frob (p • m) = t p • A.frob m
  finite : letI := action
           GroupoidCardinality.IsFinite (TwistedGroupoid t A.frob compatible)

namespace FullFibre
variable {A N} (U : A.FullFibre N)

/-- Stable mass for the full action. -/
def stable : ℂ :=
  letI := U.action
  stableCard U.finite

/-- Full mass using the character on the class of the twist. -/
def weighted (χ : TwistCoinvariants t →* ℂˣ) : ℂ :=
  letI := U.action
  weightedCard U.finite (twistWeight t A.frob U.compatible (χ.comp (twistClass t))
    (fun p => congrArg χ (Counting.twistClass_apply t p)))

end FullFibre

/-- Stable equality, the descent criterion, and the two possibilities for
the neutral weighted mass. -/
def HasFullWeight (h : GroupoidCardinality.IsFinite A.twists) : Prop :=
  ∃ U : A.FullFibre N, stableCard h = U.stable ∧
    ∀ ξ : fixedDual Y,
      (A.TrivialOnModel N ξ ↔ ∃! χ, A.DescendsTo N ξ χ) ∧
      (∀ χ, A.DescendsTo N ξ χ → A.weighted h ξ = U.weighted χ) ∧
      (¬ A.TrivialOnModel N ξ → A.weighted h ξ = 0)

end CosetFibre

/-- The full weighted comparison over the completed unramified field with
descent tested directly on full integral points. -/
def FullPicardWeightStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {J : CommGroupScheme (Spec (.of F))} [IsAffine J.X.left] [LocallyOfFiniteType J.X.hom]
    (D : RelativeComponentModelData ↥𝒪[F] F J.toGrp) (d : ReductiveLieOrbit J)
    (δ : Gal(inertiaFixedField F/F)),
    let L := CompletedField F
    let ρ := completedFieldAut F δ
    ∀ (hρ : ∀ z, ρ z ∈ Set.range (algebraMap ↥𝒪[L] L) ↔ z ∈ Set.range (algebraMap ↥𝒪[L] L)),
      IntegralConjugation d D.full L →
      ∀ (A : CosetFibre d D.neutral L ρ hρ) (h : GroupoidCardinality.IsFinite A.twists),
        A.HasFullWeight D.full h

end Langlands.Ngo

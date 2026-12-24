import Langlands.Ngo.OrdinaryCup
import Langlands.Ngo.CompletedCosetMass

/-! # Ordinary comparison by masses of completed Lie cosets -/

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
universe u i y

attribute [local instance] fieldL algebraL galoisL closedL topL ringL t2L RelativeVector.affine

section Cosets
variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] {J : CommGroupScheme (Spec (.of k))}
  (d : ReductiveLieOrbit J) (M : IntegralModel ↥𝒪[k] k J.toGrp)
variable (L : Type u) [Field L] [ValuativeRel L] [Algebra k L] [ValuativeExtension k L]
local notation "H" => d.G.affinePoints (CommAlgCat.of k L)
local notation "U" => Subgroup.map (MulEquiv.toMonoidHom (baseChangeCoeffEquiv k L d.G))
  (IntegralModel.integralPoints (d.model.baseChangeValued L))
local notation "V" => lieIntegralTest d.model d.integralLie d.lie L
local notation "c" => MulEquiv.trans (baseChangeCoeffEquiv k L J.toGrp)
  (coefficientStabilizerEquiv L d.lie.adjointAction d.point d.centralizer)

/-- Integral centralizer elements fix every integral Lie coset over the valued extension. -/
def IntegralConjugation : Prop :=
  letI := actionOnSections L d.lie.adjointAction
  ∀ g : H, g⁻¹ • (fixedSection L d.point).val ∈ V → ∀ j ∈ (M.baseChangeValued L).integralPoints,
    g⁻¹ * (c j).val * g ∈ U

/-- The cosets over the valued extension satisfying the integral Lie test. -/
abbrev LieCosets :=
  letI := actionOnSections L d.lie.adjointAction
  ↥(locus U (fixedSection L d.point).val V)

variable (ρ : L ≃ₐ[k] L) (hρ : ∀ z : L, ρ z ∈ Set.range (algebraMap ↥𝒪[L] L) ↔
  z ∈ Set.range (algebraMap ↥𝒪[L] L))
local notation "s" => picardAut M L ρ hρ
local notation "Y" => torusAction k (SeparableClosure k) J

/-- The action and Frobenius agree on representatives with centralizer
multiplication and the field automorphism. -/
def CosetLaws (a : MulAction (PicardPoints M L) (LieCosets d L)) (τ : LieCosets d L ≃ LieCosets d L) : Prop :=
  letI := a
  let val : LieCosets d L → H ⧸ U := fun m => m.val
  (∀ (m : LieCosets d L) (g : H), val m = QuotientGroup.mk g →
    val (τ m) = QuotientGroup.mk (d.G.affinePointAut ρ g)) ∧
  ∀ j (m : LieCosets d L), val (picardClass M L j • m) = (c j).val • val m

/-- A Picard action and Frobenius on the actual cosets, with coordinates on
Frobenius coinvariants for evaluating the weights. -/
structure CosetFibre where
  action : MulAction (PicardPoints M L) (LieCosets d L)
  frob : LieCosets d L ≃ LieCosets d L
  compatible : letI := action; ∀ (p : PicardPoints M L) (m : LieCosets d L), frob (p • m) = s p • frob m
  laws : CosetLaws d M L ρ action frob
  coordinates : TwistCoinvariants s ≃* Multiplicative (Y).Coinvariants

namespace CosetFibre
variable {d M L ρ hρ} (A : CosetFibre d M L ρ hρ)

/-- The groupoid of Frobenius twists, retaining automorphisms. -/
abbrev twists :=
  letI := A.action
  TwistedGroupoid s A.frob A.compatible

/-- Weight by the inverse parameter in the coordinates of the fibre. -/
def weighted (h : GroupoidCardinality.IsFinite A.twists) (ξ : fixedDual Y) : ℂ :=
  letI := A.action
  let f := (onCoinvariants Y ξ⁻¹).comp A.coordinates.toMonoidHom
  weightedCard h (twistWeight s A.frob A.compatible (f.comp (GroupTheory.twistClass s))
    (fun a => congrArg f (Counting.twistClass_apply s a)))

end CosetFibre
end Cosets

attribute [local instance] OrdinaryPair.baseField OrdinaryPair.finite OrdinaryPair.field
  OrdinaryPair.valuation OrdinaryPair.topology OrdinaryPair.localField OrdinaryPair.algebra
  cameral_isAffine cameral_locallyOfFiniteType

/-- For any two admissible integral models, reduce the ordinary comparison to
weighted and stable counts divided by their respective integral volumes. -/
def OrdinaryCosetMassStatement : Prop :=
  ∀ (P : OrdinaryPair.{u,i,y}) (Fr : Gal(SeparableClosure P.F/P.F)),
    LocalGalois.SepClosed.absoluteResidueHom P.F (SeparableClosure P.F) Fr =
      Galois.FiniteField.geometricFrobenius 𝓀[P.F] →
    let L := CompletedField P.F
    let ρ := completedFieldAut P.F (Fr.restrictNormal (inertiaFixedField P.F))
    ∃ hρ : ∀ z : L, ρ z ∈ Set.range (algebraMap ↥𝒪[L] L) ↔ z ∈ Set.range (algebraMap ↥𝒪[L] L),
    ∀ (M : IntegralModel ↥𝒪[P.F] P.F P.J.group.toGrp) (N : IntegralModel ↥𝒪[P.F] P.F P.K.group.toGrp)
      [Smooth P.s.model.group.X.hom] [ConnectedSpace (integralSpecialFibre P.F P.s.model.group).X.left]
      [Smooth P.t.model.group.X.hom] [ConnectedSpace (integralSpecialFibre P.F P.t.model.group).X.left]
      [Smooth M.group.X.hom] [ConnectedSpace (integralSpecialFibre P.F M.group).X.left]
      [Smooth N.group.X.hom] [ConnectedSpace (integralSpecialFibre P.F N.group).X.left],
    IntegralConjugation P.s M L → IntegralConjugation P.t N L →
    ∃ (A : CosetFibre P.s M L ρ hρ) (B : CosetFibre P.t N L ρ hρ),
      Nonempty (P.s.L ≃ₐ[P.F] SeparableClosure P.F) ∧
      ∀ [Finite (Skeleton A.twists)] [Finite (Skeleton B.twists)],
      ∃ (h : GroupoidCardinality.IsFinite A.twists) (g : GroupoidCardinality.IsFinite B.twists),
        letI : TopologicalSpace (rationalPoints P.J.group.toGrp) := rationalPointTopology P.F P.J.group.X
        letI : TopologicalSpace (rationalPoints P.K.group.toGrp) := rationalPointTopology P.F P.K.group.X
        letI : MeasurableSpace (rationalPoints P.J.group.toGrp) := borel _
        letI : MeasurableSpace (rationalPoints P.K.group.toGrp) := borel _
        ∀ (dt : pointMeasure P.J.group) (du : pointMeasure P.K.group) [dt.IsHaarMeasure] [du.IsHaarMeasure],
        P.Matching dt du → ∀ e : P.s.L ≃ₐ[P.F] SeparableClosure P.F,
        (P.Comparison ↔ ∀ ξ, P.IsCompletedParameter e ξ →
          A.weighted h ξ / (dt.real (M.integralPoints : Set (rationalPoints P.J.group.toGrp)) : ℂ) =
          (Nat.card P.k : ℂ) ^ P.exponent *
            (stableCard g / (du.real (N.integralPoints : Set (rationalPoints P.K.group.toGrp)) : ℂ)))

end Langlands.Ngo

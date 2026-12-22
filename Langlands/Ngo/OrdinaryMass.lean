import Langlands.Ngo.OrdinaryNormalization
import Langlands.Ngo.PicardWeight
import Langlands.Ngo.Counting.LoopNormProof
import Langlands.GroupScheme.IntegralModel.TorusNeutral

/-! # Ordinary comparison on two neutral Picard quotients -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open CategoryTheory AlgebraicGeometry MeasureTheory Multiplicative
open Langlands.GroupScheme Langlands.GroupScheme.IntegralModel
open Langlands.GroupScheme.GaloisPointComparison Langlands.AlgebraicGeometry.PointTopology
open Langlands.Endoscopy.LocalDuality
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Ngo
open Nonstandard Nonstandard.ReductiveLieOrbit Counting GroupTheory
universe u i y w t l w' t' l'

attribute [local instance] OrdinaryPair.baseField OrdinaryPair.finite OrdinaryPair.field
  OrdinaryPair.valuation OrdinaryPair.topology OrdinaryPair.localField OrdinaryPair.algebra
  fieldL algebraL galoisL closedL cameral_isAffine cameral_locallyOfFiniteType
  PicardData.fieldΩ PicardData.valuationΩ PicardData.algebraΩ PicardData.extensionΩ

namespace OrdinaryPair
variable (P : OrdinaryPair.{u,i,y})
private local instance : IsSepClosure P.F P.s.L := ⟨P.s.closedL, inferInstance⟩
local notation "Y" => torusAction P.F P.s.L P.J.group

/-- The dual coordinates in a cameral chart obtained by transferring an endoscopic lift. -/
def IsParameter (ξ : fixedDual Y) : Prop :=
  ∃ (p : P.Lift) (L : P.J.LatticeChart (algebraBaseMap P.F P.s.L)
    (P.ambientFrame p).outer.s (P.ambientFrame p).toLift),
    ∀ ν, ξ.val (ofAdd (L.cochar ν)) = P.d.κ (ofAdd ν)

variable {D : BoundedTorusModel P.J.group} {E : BoundedTorusModel P.K.group}
  (A : PicardData.{u,w,t,l} P.s D.neutral) (B : PicardData.{u,w',t',l'} P.t E.neutral)
local notation "s₀" => picardAut D.neutral A.Ω A.ρ A.hρ

/-- Count identity for the inverse dual weight on the left and the stable count on the right. -/
def MassComparison (c : TwistCoinvariants s₀ ≃* Multiplicative (Y).Coinvariants) : Prop :=
  ∀ ξ : fixedDual Y, P.IsParameter ξ →
    A.weightedCount (A.picardWeight c ξ) (fun a =>
      congrArg ((onCoinvariants Y ξ⁻¹).comp c.toMonoidHom) (Counting.twistClass_apply s₀ a)) =
      (Nat.card P.k : ℂ) ^ P.exponent * B.count

end OrdinaryPair

/-- Under comparison of the Picard and torus coordinates, the ordinary fundamental
lemma for one pair is equivalent to the identity of the two local masses. -/
def OrdinaryMassStatement : Prop :=
  ∀ (P : OrdinaryPair.{u,i,y}) {D : BoundedTorusModel P.J.group} {E : BoundedTorusModel P.K.group}
    (A : PicardData.{u,w,t,l} P.s D.neutral) (B : PicardData.{u,w',t',l'} P.t E.neutral),
    letI : IsSepClosure P.F P.s.L := ⟨P.s.closedL, inferInstance⟩
    ∀ c : TwistCoinvariants (picardAut D.neutral A.Ω A.ρ A.hρ) ≃*
      Multiplicative (torusAction P.F P.s.L P.J.group).Coinvariants,
    A.HasWeightCoordinates c → (P.Comparison ↔ P.MassComparison A B c)

end Langlands.Ngo

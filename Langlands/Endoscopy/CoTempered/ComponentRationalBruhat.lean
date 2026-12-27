import Langlands.Endoscopy.CoTempered.ComponentBruhat
import Langlands.Endoscopy.CoTempered.RationalTerminalRank
import Langlands.Representation.Aubert.General.RationalGeometricOrbitOrdering
import Langlands.Representation.Aubert.General.RationalGeometricLiftComparison
import Langlands.GroupScheme.Rational.StandardParabolicPointsProof

/-! # Opposite Bruhat representatives on the rational group -/

noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Langlands.Endoscopy.CoTempered.ComponentEuler.FixedWeyl
open Langlands.Aubert.Twisted Langlands.Endoscopy.Classification
open GroupScheme Aubert.General Aubert.General.RationalPointFamily Group.RelativeWeylIndexing
universe u u'

namespace Rational
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {L : LocalGroup.{u}}
    [LocallyCompactSpace L.identity.toSubgroup] [NonarchimedeanGroup L.identity.toSubgroup]
    {D : IndexTwo L.identity.toSubgroup} (R : RationalRealization F L.identity.toSubgroup)
    (C : IndexTwo.TerminalData D R.chart.Roots)
    {L' : LocalGroup.{u'}} {D' : IndexTwo L'.identity.toSubgroup} (O : InductionChart D D')
    (J : Finset R.chart.Roots) (θ : MulAut (Weyl R.chart.i))

abbrev system := canonicalCoxeterSystem R.chart.reductive R.chart.i R.chart.maximal
  R.chart.ν R.chart.generic
abbrev normalizer := Group.RelativeWeyl.normalizer (torusPoints R.chart.i)

/-- Compatibility of the outside action on normalizer points with the
permutation on the actual Weyl quotient. -/
def Acts : Prop :=
  ∀ n : normalizer R, ∃ n' : normalizer R,
    R.equiv n'.val = C.action.θ (R.equiv n.val) ∧ QuotientGroup.mk n' = θ (QuotientGroup.mk n)

variable [Fintype (Weyl R.chart.i)] (lift : Weyl R.chart.i → normalizer R)
  (hl : ∀ w, QuotientGroup.mk (lift w) = w)

/-- The element conjugating the standard source to the opposite source. -/
def shift : normalizer R := lift (longestRep (system R) J)⁻¹

/-- The corrected normalizer lift before transport through the chart. -/
def representative (w : Weyl R.chart.i) : normalizer R := lift w⁻¹ * (shift R J lift)⁻¹

/-- Opposite-source placement of the chart relative to the standard source. -/
def Opposite : Prop :=
  ∀ x, x ∈ parabolic R.chart.i R.chart.ν J ↔
    R.equiv ((shift R J lift).val * x * (shift R J lift).val⁻¹) ∈ O.P

variable (m : R.Matches C.family) (o : Opposite R O J lift)
  (act : Acts R C θ) (diag : Diagram (system R) J C.action.a θ)

/-- Use the equality decision of the root order, as in the removed-root family. -/
def retainedRoots {α : Type*} [Fintype α] [LinearOrder α] (s : Finset α) := sᶜ

include m o hl in
theorem bijective (s : Finset R.chart.Roots) :
    Function.Bijective (fun a : ↥(minimalReps (system R) J (retainedRoots s)) =>
      DoubleCoset.mk O.P (C.P s) (R.equiv (representative R J lift a.val).val)⁻¹) := by
  have h := doubleCoset_inv_lift_bijective R.chart.i R.chart.ν standardParabolicPointsStatement_proof
    R.chart.reductive R.chart.maximal R.chart.generic
    (canonicalPointNormalizerComparison R.chart.reductive R.chart.i R.chart.maximal)
    (canonicalPointCentralizerComparison R.chart.reductive R.chart.i R.chart.maximal)
    (system R) (canonicalLeviWeylIdentification R.chart.reductive R.chart.i R.chart.maximal
      R.chart.ν R.chart.generic) (retainedRoots s) J lift hl
  have hp : ∀ x, x ∈ parabolic R.chart.i R.chart.ν (retainedRoots s) ↔ R.equiv x ∈ C.P s := by
    intro x
    exact m.parabolic s x
  exact translated_bijective R.equiv.toMulEquiv _ _ O.P (C.P s) (shift R J lift).val o hp
    (fun a : ↥(minimalReps (system R) J (retainedRoots s)) => (lift a.val⁻¹).val)
    (h.comp (minimalRepsInvEquiv (system R) J (retainedRoots s)).bijective)

omit [LocallyCompactSpace L.identity.toSubgroup] [NonarchimedeanGroup L.identity.toSubgroup] in
include hl in
theorem representative_mk (w : Weyl R.chart.i) :
    QuotientGroup.mk (representative R J lift w) = w⁻¹ * longestRep (system R) J := by
  rw [representative, shift, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hl, hl, inv_inv]

omit [LocallyCompactSpace L.identity.toSubgroup] [NonarchimedeanGroup L.identity.toSubgroup] in
include o in
theorem mem_source {n : normalizer R} (hn : (QuotientGroup.mk n : Weyl R.chart.i) = 1) :
    R.equiv n.val ∈ O.P := by
  let z := (shift R J lift)⁻¹ * n * shift R J lift
  have hz : (QuotientGroup.mk z : Weyl R.chart.i) = 1 := by
    unfold z
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
      hn, mul_one, inv_mul_cancel]
  have hm := (o z.val).mp (levi_le_parabolic R.chart.i R.chart.ν J
    (normalizerLift_mem_levi_of_mk_eq_one R.chart.i R.chart.ν
      (canonicalPointCentralizerComparison R.chart.reductive R.chart.i R.chart.maximal) J z hz))
  rwa [show (shift R J lift).val * z.val * (shift R J lift).val⁻¹ = n.val by
    dsimp only [z, Subgroup.coe_mul, Subgroup.coe_inv]; group] at hm

include hl o act diag in
theorem equivariant (w : Weyl R.chart.i) :
    C.action.θ (R.equiv (representative R J lift w).val)⁻¹ *
      R.equiv (representative R J lift (θ w)).val ∈ O.P := by
  obtain ⟨n, he, hn⟩ := act (representative R J lift w)
  rw [map_inv, ← he, ← map_inv, ← map_mul]
  apply mem_source R O J lift o (n := n⁻¹ * representative R J lift (θ w))
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hn, representative_mk R J lift hl,
    representative_mk R J lift hl, map_mul, map_inv, diag.longest, inv_mul_cancel]

include m hl o act diag in
/-- The ordinary rational Bruhat theorem, transported to opposite induction,
with fixed cells detected on the Weyl quotient. -/
theorem bruhat : Bruhat C (system R) J θ O (fun w => R.equiv (representative R J lift w).val) := by
  refine ⟨?_, equivariant R C O J θ lift hl o act diag, bijective R C O J lift hl m o⟩
  rw [representative, shift, mul_inv_cancel, Subgroup.coe_one, map_one]

end Rational
end Langlands.Endoscopy.CoTempered.ComponentEuler.FixedWeyl

import Langlands.BaseChange.CyclicJacquetSteinbergCellModel
import Langlands.Representation.Classification.MultisegmentConstituentCharacterTwistCompatibilityProof

/-! # The segment of a phased Steinberg cut -/

noncomputable section

namespace Langlands.BaseChange.CyclicJacquetTableRefinement

open GeneralLinear Classification CategoryTheory Unramified
open CyclicCenteredSteinberg (centeredHead centeredInitial centeredHead_isSegmentHead steinberg)
open CyclicRankOneSegmentHead (segment)
open Langlands.Derivative (generalLinearRankCast)

universe u v

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

attribute [local instance] heckeFieldTopology

set_option hygiene false in
local notation "T" => F.canonicalTopologicalData

set_option hygiene false in
local notation "SmoothAt" k =>
  SmoothRep.{0, u, max u v} ℂ (GeneralLinear k F.Carrier)

/-- The phase and real shift of the centered segment for a cut of length `k`. -/
def phasedSteinbergCutSegment (n b k : ℕ) (z : ℂˣ) : (T).Segment.{max u v, u} :=
  segmentCharacterTwist ((T).unramifiedCharacter z) ((T).isOpen_ker_unramifiedCharacter z)
    ((segment F (centeredInitial.{u, v} F (k - 1)) (k - 1)).twist
      (cyclicSteinbergCutExponent n b k))

theorem phasedSteinbergCutSegment_length (n b k : ℕ) (hk : 0 < k) (z : ℂˣ) :
    (phasedSteinbergCutSegment.{u, v} F n b k z).length = k :=
  Nat.sub_add_cancel hk

theorem phasedSteinbergCutSegment_degree (n b k : ℕ) (hk : 0 < k) (z : ℂˣ) :
    (phasedSteinbergCutSegment.{u, v} F n b k z).degree = k :=
  (Nat.mul_one _).trans (phasedSteinbergCutSegment_length F n b k hk z)

/-- The shifted segment head, still indexed by the segment's degree. -/
def phasedSteinbergCutHead (n b k : ℕ) (z : ℂˣ) :
    SmoothAt (phasedSteinbergCutSegment.{u, v} F n b k z).degree :=
  let a := (k - 1 + 1) * 1
  let s := cyclicSteinbergCutExponent n b k
  ((centeredHead.{u, v} F (k - 1)).twist ((T).determinantPowerCharacter a s)
    ((T).isOpen_ker_determinantPowerCharacter a s)).twist
      ((T).determinantUnramifiedCharacter a z)
      ((T).isOpen_ker_determinantUnramifiedCharacter a z)

private theorem rankCast_twist {a b : ℕ} (e : a = b) (A : SmoothAt a)
    (χ : ∀ t, GeneralLinear t F.Carrier →* ℂˣ)
    (hχ : ∀ t, IsOpen ((χ t).ker : Set (GeneralLinear t F.Carrier))) :
    (generalLinearRankCast T e).obj (A.twist (χ a) (hχ a)) =
      ((generalLinearRankCast T e).obj A).twist (χ b) (hχ b) := by
  subst b
  rfl

/-- The phased cut is the rank transport of the head of the corresponding
shifted segment. -/
def PhasedSteinbergCutSegmentStatement (n b k : ℕ) (hk : 0 < k) (z : ℂˣ) : Prop :=
  (T).IsSegmentHead (phasedSteinbergCutSegment.{u, v} F n b k z)
      (phasedSteinbergCutHead.{u, v} F n b k z) ∧
    (generalLinearRankCast T (phasedSteinbergCutSegment_degree.{u, v} F n b k hk z)).obj
      (phasedSteinbergCutHead.{u, v} F n b k z) =
        phasedSteinbergCut.{u, v} F n b k hk z

set_option maxHeartbeats 1500000 in
theorem phasedSteinbergCut_isSegmentHead (n b k : ℕ) (hk : 0 < k) (z : ℂˣ) :
    PhasedSteinbergCutSegmentStatement.{u, v} F n b k hk z := by
  let Δ := segment F (centeredInitial.{u, v} F (k - 1)) (k - 1)
  let s := cyclicSteinbergCutExponent n b k
  let A := centeredHead.{u, v} F (k - 1)
  let B := A.twist ((T).determinantPowerCharacter Δ.degree s)
    ((T).isOpen_ker_determinantPowerCharacter Δ.degree s)
  have hB : (T).IsSegmentHead (Δ.twist s) B :=
    ((segmentConstituentRealTwistCompatibility.{u, max u v} F T) Δ s A).2.1.mp
      (centeredHead_isSegmentHead F (k - 1))
  refine ⟨?_, ?_⟩
  · exact ((segmentConstituentCharacterTwistCompatibility.{u, max u v} F T)
      (Δ.twist s) ((T).unramifiedCharacter z)
      ((T).isOpen_ker_determinantUnramifiedCharacter Δ.rank z)
      ((T).isOpen_ker_determinantUnramifiedCharacter Δ.degree z) B).2.1.mp hB
  · have hkΔ : Δ.degree = k := (Nat.mul_one _).trans (Nat.sub_add_cancel hk)
    have hcast : (generalLinearRankCast T hkΔ).obj A =
        cyclicSteinbergAtRank.{u, v} F k hk := by
      rw [cyclicSteinbergAtRank, steinberg,
        Derivative.OrderedCuspidalProductNondegeneracy.generalLinearRankCast_comp_obj]
    change (generalLinearRankCast T hkΔ).obj
      (B.twist ((T).determinantUnramifiedCharacter Δ.degree z)
        ((T).isOpen_ker_determinantUnramifiedCharacter Δ.degree z)) = _
    rw [rankCast_twist F hkΔ B (fun t => (T).determinantUnramifiedCharacter t z)
          (fun t => (T).isOpen_ker_determinantUnramifiedCharacter t z)]
    unfold B
    rw [rankCast_twist F hkΔ A (fun t => (T).determinantPowerCharacter t s)
          (fun t => (T).isOpen_ker_determinantPowerCharacter t s), hcast]
    rfl

end Langlands.BaseChange.CyclicJacquetTableRefinement

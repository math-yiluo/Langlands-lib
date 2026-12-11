import Langlands.BaseChange.CyclicJacquetCutSegment
import Langlands.Representation.Classification.SegmentLinkageOrientationProof

/-! # The unramified phases of the Steinberg cut segments -/

noncomputable section

namespace Langlands.BaseChange.CyclicJacquetTableRefinement

open GeneralLinear Classification CategoryTheory Unramified PadicField.TopologicalData
open CyclicCenteredSteinberg (centeredInitial)
open CyclicRankOneSegmentHead (segment shiftedParameter)

universe u v

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

attribute [local instance] heckeFieldTopology

set_option hygiene false in
local notation "T" => F.canonicalTopologicalData

private abbrev trivialLine : SupercuspidalRep.{u, max u v} (F := F.Carrier) (n := 1) :=
  Correspondence.rankOneSupercuspidalObject F (Unramified.character F 1)

private abbrev trivialDatum : (T).CuspidalDatum.{max u v, u} :=
  ⟨1, Nat.one_pos, (trivialLine.{u, v} F).isoClass⟩

/-- The cuspidal class on the rank-one line of phase `z` with real exponent `s`. -/
def rankOnePhasedDatum (z : ℂˣ) (s : ℝ) : (T).CuspidalDatum.{max u v, u} :=
  (cuspidalCharacterTwist ((T).unramifiedCharacter z) ((T).isOpen_ker_unramifiedCharacter z)
    (trivialDatum.{u, v} F)).twist s

@[simp]
theorem rankOnePhasedDatum_twist (z : ℂˣ) (s t : ℝ) :
    (rankOnePhasedDatum.{u, v} F z s).twist t = rankOnePhasedDatum.{u, v} F z (t + s) :=
  CuspidalDatum.twist_twist _ _ _

private def phasedRankOneRep (z : ℂˣ) (s : ℝ) :
    SupercuspidalRep.{u, max u v} (F := F.Carrier) (n := 1) :=
  let A := (trivialLine.{u, v} F).twist ((T).determinantUnramifiedCharacter 1 z)
    ((T).isOpen_ker_determinantUnramifiedCharacter 1 z) (ker_determinant_le_ker_comp _)
  A.twist ((T).determinantPowerCharacter 1 s) ((T).isOpen_ker_determinantPowerCharacter 1 s)
    ((T).ker_determinant_le_ker_determinantPowerCharacter 1 s)

private theorem phasedRankOneRep_uniformizer (z : ℂˣ) (s : ℝ) (x : (phasedRankOneRep.{u, v} F z s).obj) :
    (phasedRankOneRep F z s).obj.representation (GeneralLinear.scalar (T).uniformizerUnit) x =
      (shiftedParameter F z s : ℂ) • x := by
  let g : GeneralLinear 1 F.Carrier := GeneralLinear.scalar (T).uniformizerUnit
  have hg : determinant g = (T).uniformizerUnit := by
    change Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.scalar (Fin 1)
      (T).uniformizerUnit) = _
    rw [Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin, pow_one]
  change ((T).determinantPowerCharacter 1 s g : ℂ) •
      ((T).determinantUnramifiedCharacter 1 z g : ℂ) •
      (Unramified.character F (1 : ℂˣ) (determinant g) : ℂ) • x = _
  simp only [Unramified.character_apply, Units.val_one, one_smul,
    determinantUnramifiedCharacter_apply, hg, uniformizerUnit_val, (T).ord_uniformizer,
    zpow_one, smul_smul]
  change ((realPowerCharacter (T).normalizedAbsUnits s (determinant g) : ℂ) * (z : ℂ)) • x = _
  rw [hg]
  rfl

private theorem shiftedParameter_phase_eq {z w : ℂˣ} (hz : ‖(z : ℂ)‖ = 1)
    (hw : ‖(w : ℂ)‖ = 1) {s t : ℝ}
    (h : (shiftedParameter F z s : ℂ) = (shiftedParameter F w t : ℂ)) : z = w := by
  let a := (T).normalizedAbs (T).uniformizer
  have ha : 0 < a :=
    (T).normalizedAbs_pos (Units.ne_zero (T).uniformizerUnit)
  have hs : 0 < a ^ s := Real.rpow_pos_of_pos ha _
  have ht : 0 < a ^ t := Real.rpow_pos_of_pos ha _
  simp only [shiftedParameter, Units.val_mul, coe_realPowerCharacter] at h
  change (↑(a ^ s) : ℂ) * (z : ℂ) = (↑(a ^ t) : ℂ) * (w : ℂ) at h
  have habs : a ^ s = a ^ t := by
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, abs_of_pos ht,
      hz, hw, mul_one] using congrArg (fun q : ℂ => ‖q‖) h
  rw [habs] at h
  exact Units.ext (mul_left_cancel₀ (by exact_mod_cast ht.ne') h)

/-- The cuspidal class determines its norm-one phase, independently of the real shift. -/
theorem rankOnePhasedDatum_phase_eq {z w : ℂˣ} (hz : ‖(z : ℂ)‖ = 1)
    (hw : ‖(w : ℂ)‖ = 1) {s t : ℝ}
    (h : rankOnePhasedDatum.{u, v} F z s = rankOnePhasedDatum.{u, v} F w t) : z = w := by
  let A := phasedRankOneRep.{u, v} F z s
  let B := phasedRankOneRep.{u, v} F w t
  change CuspidalDatum.mk 1 Nat.one_pos A.isoClass =
    CuspidalDatum.mk 1 Nat.one_pos B.isoClass at h
  simp only [CuspidalDatum.mk.injEq, heq_eq_eq, true_and] at h
  obtain ⟨i⟩ := (A.isoClass_eq_iff B).mp h
  let e := SmoothRep.equivOfIso ((supercuspidalProperty (F := F.Carrier) (n := 1)).ι.mapIso i)
  let : Nontrivial A.obj := by
    change Nontrivial (ULift.{max u v} ℂ)
    infer_instance
  obtain ⟨x, hx⟩ := exists_ne (0 : A.obj)
  have he : e x ≠ 0 := e.toLinearEquiv.map_ne_zero_iff.mpr hx
  have hlin := Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap
    (GeneralLinear.scalar (T).uniformizerUnit) x
  change e ((phasedRankOneRep F z s).obj.representation
    (GeneralLinear.scalar (T).uniformizerUnit) x) =
      (phasedRankOneRep F w t).obj.representation (GeneralLinear.scalar (T).uniformizerUnit)
        (e x) at hlin
  rw [phasedRankOneRep_uniformizer, phasedRankOneRep_uniformizer] at hlin
  change e.toLinearEquiv ((shiftedParameter F z s : ℂ) • x) = _ at hlin
  rw [map_smul] at hlin
  exact shiftedParameter_phase_eq F hz hw (smul_left_injective ℂ he hlin)

private theorem phasedSteinbergCutSegment_base (n b k : ℕ) (z : ℂˣ) :
    (phasedSteinbergCutSegment.{u, v} F n b k z).base =
      rankOnePhasedDatum.{u, v} F z
        (cyclicSteinbergCutExponent n b k - ((((k - 1 + 1 : ℕ) : ℝ) - 1) / 2)) := by
  let s := cyclicSteinbergCutExponent n b k
  let t := (((k - 1 + 1 : ℕ) : ℝ) - 1) / 2
  change cuspidalCharacterTwist ((T).unramifiedCharacter z)
    ((T).isOpen_ker_unramifiedCharacter z) (((trivialDatum.{u, v} F).twist (-t)).twist s) =
      rankOnePhasedDatum.{u, v} F z (s - t)
  rw [CuspidalDatum.twist_twist, cuspidalCharacterTwist_twist]
  rfl

/-- Every member of a cut segment has the phase of the cut's source row. -/
theorem phasedSteinbergCutSegment_member (n b k : ℕ) (z : ℂˣ) (i : ℕ) :
    (phasedSteinbergCutSegment.{u, v} F n b k z).member i =
      rankOnePhasedDatum.{u, v} F z
        ((i : ℝ) + (cyclicSteinbergCutExponent n b k - ((((k - 1 + 1 : ℕ) : ℝ) - 1) / 2))) := by
  rw [Segment.member, phasedSteinbergCutSegment_base, rankOnePhasedDatum_twist]

/-- Cuts with different norm-one phases are unlinked. -/
def PhasedSteinbergCutsUnlinkedStatement : Prop :=
  ∀ (n b k n' b' k' : ℕ) (z w : ℂˣ), ‖(z : ℂ)‖ = 1 → ‖(w : ℂ)‖ = 1 → z ≠ w →
    ¬ (phasedSteinbergCutSegment.{u, v} F n b k z).IsLinked
      (phasedSteinbergCutSegment.{u, v} F n' b' k' w)

theorem phasedSteinbergCuts_unlinked : PhasedSteinbergCutsUnlinkedStatement.{u, v} F := by
  intro n b k n' b' k' z w hz hw hzw h
  rcases h.precedes_or_precedes with H | H
  · obtain ⟨i, -, hi⟩ := H.2
    rw [phasedSteinbergCutSegment_base, phasedSteinbergCutSegment_base,
      rankOnePhasedDatum_twist] at hi
    exact hzw (rankOnePhasedDatum_phase_eq F hw hz hi).symm
  · obtain ⟨i, -, hi⟩ := H.2
    rw [phasedSteinbergCutSegment_base, phasedSteinbergCutSegment_base,
      rankOnePhasedDatum_twist] at hi
    exact hzw (rankOnePhasedDatum_phase_eq F hz hw hi)

end Langlands.BaseChange.CyclicJacquetTableRefinement

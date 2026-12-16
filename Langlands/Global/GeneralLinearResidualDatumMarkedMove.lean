import Langlands.Global.GeneralLinearResidualDatumReindexPlane
import Langlands.Global.GeneralLinearResidualDatumTubeShift
import Langlands.Global.GeneralLinearResidualIntervalMarkedEntries

/-! # Marked contributions of a singleton shift -/
noncomputable section
open Langlands.Analysis MeasureTheory Set Submodule NumberField
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Langlands.Global.GeneralLinearResidual.DatumGramContour
variable {F : Type} [Field F] [NumberField F] {a b : ℕ} {d : Fin b → ℕ}
    {hd : ∑ i, (d i + 1) = a + 1} (C : DatumGramContour F a d hd) (hc : C.HasCorootChart)
    (g : Fin C.l → (Fin b → ℂ) → ℂ) (f : (Fin b → ℝ) → ℂ)
    {D : HeightIntervalChart b} {x : D.Centre} {u : IntervalCentreEuclideanSpace D.m D.d}
    {j : Fin D.k} {c r : ℝ} (M : D.IsSingletonSegment x u j c r)
local notation "Y" => (Fin b → ℝ)

/-- Jump on the crossing hyperplane with its Euclidean measure, before a
choice of parametrization by the shorter chart. -/
def crossingBlockEntry {h : Fin D.k} (hr : D.d j = D.d h) : Y → Y → ℂ :=
  (2 * Real.pi : ℂ) • (√((D.m j : ℝ) * (D.m h : ℝ) / ((D.m j : ℝ) + (D.m h : ℝ))) : ℂ) •
    groupedPlanePairing (fun y z (v : (ℝ ∙ intervalCentreDifferenceUnitNormal D.hm hr)ᗮ) =>
      C.blockSum hc f (fun i => D.transverseResidue j h (g i)) y z (D.crossingParameter x M.hu j h c v))

theorem crossingBlockEntry_eq {h : Fin D.k} {hr : D.d j = D.d h}
    {B : HeightIntervalChart b} {y : B.Centre} (H : D.IsCrossingChart x M.hu hr c B y) :
    C.crossingBlockEntry hc g f M hr = C.joinedBlockEntry hc g f D j h B y := by
  unfold crossingBlockEntry joinedBlockEntry
  rw [H.groupedEntry_eq]

variable [CompactSpace (AdeleQuotient F)] {L : Fin D.k → PositiveRankCuspidalClass F}
    {S : ∀ i, CuspidalOperatorRealization F (d i)} (hL : D.HasDatumLabels S L)

private def jumpAtTarget (h : ↥(D.joinTargets L j)) : Y → Y → ℂ :=
  C.crossingBlockEntry hc g f M (hL.rank_eq (HeightIntervalChart.mem_joinTargets.mp h.property).2)

/-- The stationary term at singleton marks and the jump at each lengthened
mark, indexed by the ordered list following the moving singleton. -/
def markedBlockEntry : MarkedIntervalList (PositiveRankCuspidalClass F) → Y → Y → ℂ :=
  intervalMoveEntries (L j) (D.tailIntervals L (j.val + 1)) (D.groupedEntry x (C.blockSum hc f g))
    (fun k => C.jumpAtTarget hc g f M hL ((D.joinTargetsEquiv L j).symm k))

variable {C hc g f M hL}

theorem markedBlockEntry_insert (k : Fin ((D.tailIntervals L (j.val + 1)).length + 1)) :
    C.markedBlockEntry hc g f M hL (markInsertion (L j) (D.tailIntervals L (j.val + 1)) k) =
      D.groupedEntry x (C.blockSum hc f g) := intervalMoveEntries_insert k

theorem markedBlockEntry_join (h : ↥(D.joinTargets L j)) :
    C.markedBlockEntry hc g f M hL
        (markInterval (D.tailIntervals L (j.val + 1)) (D.joinTargetsEquiv L j h).val).lengthen =
      C.crossingBlockEntry hc g f M (hL.rank_eq (HeightIntervalChart.mem_joinTargets.mp h.property).2) := by
  unfold markedBlockEntry
  rw [intervalMoveEntries_join (D.joinTargetsEquiv L j h)]
  rw [Equiv.symm_apply_apply]
  rfl

/-- The local move equality for the explicit marked entries needs only real
tube estimates along the moving segment. -/
theorem isIntervalMove_markedBlockEntry (M : D.IsSingletonSegment x u j c r)
    (hL : D.HasDatumLabels S L) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f)
    (H : ∀ q ∈ Icc 0 r, C.HasRealTubeBounds hc g L (D.segmentCentre x u q)) :
    IsIntervalMove (L j) (D.tailIntervals L (j.val + 1))
      (D.groupedEntry (D.segmentCentre x u r) (C.blockSum hc f g)) (C.markedBlockEntry hc g f M hL) := by
  obtain ⟨B, y, i, σ, hB, he⟩ := singleton_shift_of_tubes M hL hf hs H
  apply isIntervalMove_entries
  refine he.trans (congrArg (_ + ·) (Fintype.sum_equiv (D.joinTargetsEquiv L j) _ _ ?_))
  intro h
  simp only [Equiv.symm_apply_apply]
  exact (C.crossingBlockEntry_eq hc g f M (hB h).2.2).symm

/-- The stationary value on the actual chart with the singleton moved into
the chosen gap, retaining admissibility and separation. -/
theorem markedBlockEntry_insertionChart {R η : ℝ} (M : D.IsSingletonSegment x u j c r)
    (hL : D.HasDatumLabels S L) (hx : D.IsAdmissibleCentre x j.val R η)
    (k : Fin ((D.tailIntervals L (j.val + 1)).length + 1)) :
    let l := D.insertionSlot L j k
    let e := HeightIntervalChart.insertionPerm j l (D.le_insertionSlot L j k)
    let B := D.reindex e
    let y := D.reindexCentre e x
    B.HasDatumLabels S (L ∘ e) ∧ B.IsAdmissibleCentre y j.val R η ∧ B.SeparatedModHalf y univ ∧
      B.markTail (L ∘ e) j.val l (D.le_insertionSlot L j k) =
        markInsertion (L j) (D.tailIntervals L (j.val + 1)) k ∧
      C.markedBlockEntry hc g f M hL (B.markTail (L ∘ e) j.val l (D.le_insertionSlot L j k)) =
        B.groupedEntry y (C.blockSum hc f g) := by
  intro l e B y
  have he : ∀ i : Fin D.k, i.val < j.val → e i = i :=
    fun _ hi => HeightIntervalChart.insertionPerm_before j l _ hi
  have hm : B.markTail (L ∘ e) j.val l (D.le_insertionSlot L j k) =
      markInsertion (L j) (D.tailIntervals L (j.val + 1)) k := D.markTail_insertion L j M.hj k
  refine ⟨hL.reindex e, hx.reindex he, M.hsep.reindex e, hm, ?_⟩
  rw [hm, markedBlockEntry_insert]
  exact (D.groupedEntry_reindex e x _).symm

/-- A join is represented at the raised centre of the shorter labelled
chart. Its underlying base is separated and admissible. -/
theorem markedBlockEntry_joinChart {R η : ℝ} (M : D.IsSingletonSegment x u j c r)
    (hL : D.HasDatumLabels S L) (hx : D.IsAdmissibleCentre x j.val R η)
    (h : ↥(D.joinTargets L j)) :
    ∃ (B : HeightIntervalChart b) (y : B.Centre) (i : Fin B.k) (σ : Fin B.k → Fin D.k)
      (hi : j.val ≤ i.val),
      B.HasDatumLabels S (L ∘ σ) ∧ D.IsJoinBase x j h.val B y i σ ∧
      B.IsAdmissibleCentre y j.val R η ∧ B.SeparatedModHalf y univ ∧
      D.IsCrossingChart x M.hu (hL.rank_eq (HeightIntervalChart.mem_joinTargets.mp h.property).2)
        c B (B.raiseCentre y i (1 / 2)) ∧
      B.markTail (L ∘ σ) j.val i hi =
        (markInterval (D.tailIntervals L (j.val + 1)) (D.joinTargetsEquiv L j h).val).lengthen ∧
      C.markedBlockEntry hc g f M hL (B.markTail (L ∘ σ) j.val i hi) =
        C.joinedBlockEntry hc g f D j h B (B.raiseCentre y i (1 / 2)) := by
  have ht := HeightIntervalChart.mem_joinTargets.mp h.property
  obtain ⟨B, y, i, σ, hB, hJ, hC⟩ := hL.exists_joinBase x M.hu M.hj ht.1.ne ht.2 M.hc M.hdir
  have hm := hJ.markTail_eq (h := h) hC.1
  refine ⟨B, y, i, σ, hJ.tail ht.1, hB, hJ, hJ.admissible hx, hJ.separated M.hsep, hC, hm, ?_⟩
  rw [hm, markedBlockEntry_join]
  exact C.crossingBlockEntry_eq hc g f M hC

end Langlands.Global.GeneralLinearResidual.DatumGramContour

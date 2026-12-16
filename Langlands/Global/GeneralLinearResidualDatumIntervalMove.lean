import Langlands.Global.GeneralLinearResidualDatumStripSubdivision
import Langlands.Global.GeneralLinearResidualIntervalContourDescent

/-! # Marked interval contributions from a translated block shift -/
noncomputable section
open Filter Langlands.Analysis MeasureTheory Set Submodule NumberField
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Langlands.Global.GeneralLinearResidual
namespace DatumGramContour
variable {F : Type} [Field F] [NumberField F] {a b : ℕ} {d : Fin b → ℕ}
    {hd : ∑ i, (d i + 1) = a + 1} (C : DatumGramContour F a d hd) (hc : C.HasCorootChart)
    (g : Fin C.l → (Fin b → ℂ) → ℂ) (f : (Fin b → ℝ) → ℂ)
    (D : HeightIntervalChart b) (j h : Fin D.k)
local notation "Y" => (Fin b → ℝ)

/-- The jump on a specified joined chart, including the one-dimensional
contour factor and the change of Euclidean measure. -/
def joinedBlockEntry (B : HeightIntervalChart b) (x' : B.Centre) : Y → Y → ℂ :=
  (2 * Real.pi : ℂ) • (√((D.m j : ℝ) * (D.m h : ℝ) / ((D.m j : ℝ) + (D.m h : ℝ))) : ℂ) •
    B.groupedEntry x' (C.blockSum hc f (fun i => D.transverseResidue j h (g i)))

variable {C hc g f D j h} [CompactSpace (AdeleQuotient F)] {L : Fin D.k → PositiveRankCuspidalClass F}
    {S : ∀ i, CuspidalOperatorRealization F (d i)} {x : D.Centre}
    {u : IntervalCentreEuclideanSpace D.m D.d} {c l r : ℝ}
    {p : List (LabelledInterval (PositiveRankCuspidalClass F))}
    {I : MarkedIntervalList (PositiveRankCuspidalClass F) → (Fin b → ℝ) → (Fin b → ℝ) → ℂ}

omit [CompactSpace (AdeleQuotient F)] in
theorem joinedBlockEntry_eq {B B' : HeightIntervalChart b} {y : B.Centre} {y' : B'.Centre}
    {hu : ‖u‖ = 1} {hr : D.d j = D.d h}
    (hB : D.IsCrossingChart x hu hr c B y) (hB' : D.IsCrossingChart x hu hr c B' y') :
    C.joinedBlockEntry hc g f D j h B y = C.joinedBlockEntry hc g f D j h B' y' := by
  unfold joinedBlockEntry
  rw [← hB.groupedEntry_eq, ← hB'.groupedEntry_eq]

theorem HasIsolatedBlockCrossing.label (H : C.HasIsolatedBlockCrossing hc g L x u j c h) :
    h ≠ j ∧ L h = L j := by
  obtain ⟨M, rfl, rfl, rfl, rfl, hset, hlabel, _⟩ := H
  have hh : h ∈ D.alignedCrossings M.t M.P := by simp [hset]
  refine ⟨by rintro rfl; exact M.notMem_crossings hh, ?_⟩
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hh
  obtain ⟨hp, ho⟩ := Finset.mem_filter.mp hp
  rw [← M.hfirst p hp ho, hlabel p hp]

/-- Identify the jumps with the positions of the same label. The shorter
chart can be chosen separately for each crossing. -/
theorem isIntervalMove_of_isolated (hL : D.HasDatumLabels S L) (hu : ‖u‖ = 1)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) (hlr : l ≤ r)
    {A : Finset (Fin D.k)} (e : A ≃ ↥(intervalPositions (L j) p))
    (hin : ∀ h ∈ A, D.crossingTime x j c h ∈ Ioo l r)
    (hx : D.SeparatedModHalf x {j}ᶜ) (hcpos : 0 < c)
    (hreg : ∀ a ∈ Icc l r, (∀ h ∈ A, D.crossingTime x j c h ≠ a) →
      ∃ s t, a ∈ Ioo s t ∧ C.HasRegularBlockStrip hc g x u s t)
    (H : ∀ h ∈ A, C.HasIsolatedBlockCrossing hc g L x u j c h)
    (hbase : ∀ k, I (markInsertion (L j) p k) = C.blockEntryAt hc g x u f l)
    (hjoin : ∀ h : A, ∃ (B : HeightIntervalChart b) (x' : B.Centre) (hr : D.d j = D.d h),
      D.IsCrossingChart x hu hr c B x' ∧
      I (markInterval p (e h)).lengthen = C.joinedBlockEntry hc g f D j h B x') :
    IsIntervalMove (L j) p (C.blockEntryAt hc g x u f r) I := by
  have hsub : (A : Set (Fin D.k)) ⊆ {j}ᶜ := fun h hh => (H h hh).label.1
  have hinj := (hx.injOn_crossingTime j hcpos.ne').mono hsub
  choose B x' hr hB hentry using hjoin
  have he := blockEntryAt_shift_of_isolated hL hu hf hs hlr hin hinj hreg H
    (B := B) (x' := x') (fun h => ⟨hr h, hB h⟩)
  refine ⟨_, hbase, he.trans ?_⟩
  rw [Finset.smul_sum, ← Finset.sum_attach (intervalPositions (L j) p)]
  congr 1
  exact Fintype.sum_equiv e _ _ (fun h => (hentry h).symm)

/-- It suffices to know the marked identification on separated shorter
charts with the inherited labels. -/
theorem isIntervalMove_of_separated (hL : D.HasDatumLabels S L) (hu : ‖u‖ = 1)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) (hlr : l ≤ r)
    {A : Finset (Fin D.k)} (e : A ≃ ↥(intervalPositions (L j) p))
    (hin : ∀ h ∈ A, D.crossingTime x j c h ∈ Ioo l r)
    (hx : D.SeparatedModHalf x {j}ᶜ) (hcpos : 0 < c)
    (hreg : ∀ a ∈ Icc l r, (∀ h ∈ A, D.crossingTime x j c h ≠ a) →
      ∃ s t, a ∈ Ioo s t ∧ C.HasRegularBlockStrip hc g x u s t)
    (H : ∀ h ∈ A, C.HasIsolatedBlockCrossing hc g L x u j c h)
    (hbase : ∀ k, I (markInsertion (L j) p k) = C.blockEntryAt hc g x u f l)
    (hjoin : ∀ h : A, ∀ (B : HeightIntervalChart b) (x' : B.Centre) (L' : Fin B.k → PositiveRankCuspidalClass F),
      B.HasDatumLabels S L' → B.SeparatedModHalf x' univ → ∀ hr : D.d j = D.d h,
      D.IsCrossingChart x hu hr c B x' →
      I (markInterval p (e h)).lengthen = C.joinedBlockEntry hc g f D j h B x') :
    IsIntervalMove (L j) p (C.blockEntryAt hc g x u f r) I := by
  apply isIntervalMove_of_isolated hL hu hf hs hlr e hin hx hcpos hreg H hbase
  intro h
  obtain ⟨B, x', L', hL', hx', hr, hB⟩ := (H h h.property).exists_chart hL hu hx
  exact ⟨B, x', hr, hB, hjoin h B x' L' hL' hx' hr hB⟩

end DatumGramContour
end Langlands.Global.GeneralLinearResidual

import Langlands.Global.GeneralLinearResidualDatumRealTube
import Langlands.Global.GeneralLinearResidualDatumIntervalMove

/-! # From real tubes to the singleton contour formula -/
noncomputable section
open Langlands.Analysis MeasureTheory Set Submodule NumberField
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Langlands.Global.GeneralLinearResidual.DatumGramContour
variable {F : Type} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] {a b : ℕ} {d : Fin b → ℕ}
    {hd : ∑ i, (d i + 1) = a + 1} (C : DatumGramContour F a d hd) (hc : C.HasCorootChart)
    {D : HeightIntervalChart b} (g : Fin C.l → (Fin b → ℂ) → ℂ) (L : Fin D.k → PositiveRankCuspidalClass F)
    (x : D.Centre)
local notation "Y" => (Fin b → ℝ)
local notation "Z" => (Fin b → ℂ)

/-- Analytic data at a single real plane. Polynomial growth is needed only
on the interval subspace. The cleared extension concerns the translated sum. -/
def HasRealTubeBounds : Prop :=
  let t := D.floorTop x
  let P := D.realPairs x L
  ∃ ε : ℝ, 0 < ε ∧
    (∃ (A : ℝ) (N : ℕ), 0 ≤ A ∧ ∀ s ∈ D.realTube x ε, D.restrictBlocks s = s →
      D.alignedDenominator t P s ≠ 0 → ∀ i,
        ‖D.alignedDenominator t P s * g i s‖ ≤ A * (1 + ‖s‖) ^ N) ∧
    (∀ p ∈ D.alignedPairs t P 0, ∀ s ∈ D.realTube x ε, s p.1 = s p.2 →
      D.alignedDenominator t P s ≠ 0 → ∀ w ∈ C.weylSlots hc,
        g (C.indexOfSlot hc (w * Equiv.swap p.1 p.2)) s = -g (C.indexOfSlot hc w) s) ∧
    ∀ f : Y → ℂ, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      ∀ y z, ∃ H : Z → ℂ, DifferentiableOn ℂ H (D.realTube x ε) ∧ ∀ s ∈ D.realTube x ε,
        D.alignedDenominator t P s ≠ 0 → H s = D.alignedDenominator t P s * C.blockSum hc f g y z s

variable {C hc g L x} {u : IntervalCentreEuclideanSpace D.m D.d} {q c r : ℝ}
    {j h : Fin D.k} {S : ∀ i, CuspidalOperatorRealization F (d i)}
    {f : (Fin b → ℝ) → ℂ}

/-- An individual holomorphic clearing for each coefficient suffices when
it is available. -/
theorem HasRealTubeBounds.of_cleared {ε A : ℝ} (hε : 0 < ε) (hA : 0 ≤ A) (N : ℕ)
    (G : Fin C.l → Z → ℂ)
    (hdG : ∀ i, DifferentiableOn ℂ (G i) (D.realTube x ε))
    (hG : ∀ s ∈ D.realTube x ε, D.alignedDenominator (D.floorTop x) (D.realPairs x L) s ≠ 0 →
      ∀ i, G i s = D.alignedDenominator (D.floorTop x) (D.realPairs x L) s * g i s)
    (hb : ∀ s ∈ D.realTube x ε, D.restrictBlocks s = s → ∀ i, ‖G i s‖ ≤ A * (1 + ‖s‖) ^ N)
    (hneg : ∀ p ∈ D.alignedPairs (D.floorTop x) (D.realPairs x L) 0, ∀ s ∈ D.realTube x ε,
      s p.1 = s p.2 → ∀ w ∈ C.weylSlots hc,
        G (C.indexOfSlot hc (w * Equiv.swap p.1 p.2)) s = -G (C.indexOfSlot hc w) s) :
    C.HasRealTubeBounds hc g L x := by
  refine ⟨ε, hε, ⟨A, N, hA, ?_⟩, ?_, ?_⟩
  · intro s hs hr hn i
    rw [← hG s hs hn i]
    exact hb s hs hr i
  · intro p hp s hs he hn w hw
    apply mul_left_cancel₀ hn
    rw [mul_neg, ← hG s hs hn, ← hG s hs hn, hneg p hp s hs he w hw]
  · intro f hf hs y z
    refine ⟨C.blockSum hc f G y z, ?_, ?_⟩
    · unfold blockSum
      exact DifferentiableOn.fun_sum fun i _ =>
        (((C.differentiable_laplaceWeight hf hs i).differentiableOn).mul (hdG i)).mul
          (weylHeightTest_differentiable (C.weylOrder hc i) y z).differentiableOn
    · intro s hmem hn
      rw [blockSum, blockSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hG s hmem hn]
      ring

omit [CompactSpace (AdeleQuotient F)] in
theorem exists_clearedDiscGrowth_of_tube {ε : ℝ} (hε : 0 < ε)
    {t : Fin D.k → ℤ} {P : Finset (Fin D.k × Fin D.k)}
    (hg : ∃ (A : ℝ) (N : ℕ), 0 ≤ A ∧ ∀ s ∈ D.realTube (D.segmentCentre x u q) ε,
      D.restrictBlocks s = s → D.alignedDenominator t P s ≠ 0 → ∀ i,
        ‖D.alignedDenominator t P s * g i s‖ ≤ A * (1 + ‖s‖) ^ N) :
    ∃ l v : ℝ, q ∈ Ioo l v ∧
      C.HasClearedDiscGrowth g x u l v t P (D.realTube (D.segmentCentre x u q) ε) := by
  obtain ⟨A, N, hA, hb⟩ := hg
  obtain ⟨l, v, R, hq, hR, hm⟩ := D.exists_strip_realTube x u q hε (D.alignedPairs t P 1).card
  refine ⟨l, v, hq, R, A, N, hR, hA, ?_⟩
  intro w ζ hζ z hz
  have hs := hm w ζ hζ z hz
  exact ⟨hs, hb _ hs (D.restrictBlocks_perturbed x u w ζ z)⟩

theorem HasRealTubeBounds.regular (H : C.HasRealTubeBounds hc g L (D.segmentCentre x u q))
    (hL : D.HasDatumLabels S L)
    (hz : ∀ p ∈ D.realPairs (D.segmentCentre x u q) L,
      D.alignedPoleOrder (D.floorTop (D.segmentCentre x u q)) p = 0) :
    ∃ l v, q ∈ Ioo l v ∧ C.HasRegularBlockStrip hc g x u l v := by
  obtain ⟨ε, hε, hg, hneg, hh⟩ := H
  obtain ⟨l, v, hq, hb⟩ := exists_clearedDiscGrowth_of_tube hε hg
  refine ⟨l, v, hq, _, _, _, fun _ hp => HeightIntervalChart.realPairs_oriented hp,
    fun _ hp => hL.rank_eq (HeightIntervalChart.mem_realPairs.mp hp).2.1, hz,
    D.isOpen_realTube _ _, hb, hneg, hh⟩

theorem HasRealTubeBounds.isolated (M : D.IsSingletonSegment x u j c r)
    (ht : h ∈ D.joinTargets L j) (he : D.crossingTime x j c h = q)
    (H : C.HasRealTubeBounds hc g L (D.segmentCentre x u q)) :
    C.HasIsolatedBlockCrossing hc g L x u j c h := by
  obtain ⟨ε, hε, hg, hneg, hh⟩ := H
  obtain ⟨l, v, hq, hb⟩ := exists_clearedDiscGrowth_of_tube hε hg
  exact ⟨M.isolatedMove ht he hq, rfl, rfl, rfl, rfl, M.crossings_eq ht he,
    fun _ hp => (HeightIntervalChart.mem_realPairs.mp hp).2.1,
    _, D.isOpen_realTube _ _, hb, hneg, hh⟩

/-- The singleton contour formula from data on tubes at the successive real
planes. Each summand is evaluated on a shorter labelled chart, half a step
above the base inherited by deletion. -/
theorem singleton_shift_of_tubes (M : D.IsSingletonSegment x u j c r)
    (hL : D.HasDatumLabels S L) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f)
    (H : ∀ q ∈ Icc 0 r, C.HasRealTubeBounds hc g L (D.segmentCentre x u q)) :
    ∃ (B : ↥(D.joinTargets L j) → HeightIntervalChart b)
      (y : ∀ h, (B h).Centre) (i : ∀ h, Fin (B h).k) (σ : ∀ h, Fin (B h).k → Fin D.k),
      (∀ h, (B h).HasDatumLabels S (L ∘ σ h) ∧ D.IsJoinBase x j h.val (B h) (y h) (i h) (σ h) ∧
        D.IsCrossingChart x M.hu (hL.rank_eq (HeightIntervalChart.mem_joinTargets.mp h.property).2)
          c (B h) ((B h).raiseCentre (y h) (i h) (1 / 2))) ∧
      D.groupedEntry (D.segmentCentre x u r) (C.blockSum hc f g) =
        D.groupedEntry x (C.blockSum hc f g) + ∑ h : ↥(D.joinTargets L j),
          C.joinedBlockEntry hc g f D j h (B h) ((B h).raiseCentre (y h) (i h) (1 / 2)) := by
  have htarget (h : ↥(D.joinTargets L j)) := HeightIntervalChart.mem_joinTargets.mp h.property
  choose B y i σ hB using fun h : ↥(D.joinTargets L j) =>
    hL.exists_joinBase x M.hu M.hj (htarget h).1.ne (htarget h).2 M.hc M.hdir
  refine ⟨B, y, i, σ, hB, ?_⟩
  have hin : ∀ h ∈ D.joinTargets L j, D.crossingTime x j c h ∈ Ioo 0 r :=
    fun _ hh => M.interior (HeightIntervalChart.mem_joinTargets.mp hh).1
  have hinj := (M.hsep.injOn_crossingTime j M.hc.ne').mono (subset_univ (D.joinTargets L j : Set _))
  have hshift := blockEntryAt_shift_of_isolated hL M.hu hf hs M.hr.le hin hinj
    (fun q hq hfree => (H q hq).regular hL (M.zero_of_away hq hfree))
    (fun h hh => (H _ (Ioo_subset_Icc_self (hin h hh))).isolated M hh rfl)
    (B := B) (x' := fun h => (B h).raiseCentre (y h) (i h) (1 / 2))
    (fun h => ⟨hL.rank_eq (htarget h).2, (hB h).2.2⟩)
  simpa only [blockEntryAt, zero_smul, add_zero, HeightIntervalChart.segmentCentre, Finset.smul_sum, joinedBlockEntry,
    ← Finset.attach_eq_univ] using hshift

end Langlands.Global.GeneralLinearResidual.DatumGramContour

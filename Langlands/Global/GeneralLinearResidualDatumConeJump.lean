import Langlands.Global.GeneralLinearResidualDatumConeGeometry

/-! # Removing the directly shiftable terms of every singleton jump -/
noncomputable section
open Langlands.Analysis MeasureTheory Set NumberField
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace Langlands.Global.GeneralLinearResidual.DatumGramContour
variable {F : Type} [Field F] [NumberField F] {a b : ℕ} {d : Fin b → ℕ}
    {hd : ∑ i, (d i + 1) = a + 1} {C : DatumGramContour F a d hd} {hc : C.HasCorootChart}
    {B : HeightIntervalChart b} {y : B.Centre} {g R : Fin C.l → (Fin b → ℂ) → ℂ}
    {f : (Fin b → ℝ) → ℂ} {α : Type*} {L : Fin b → α} {j h : Fin b}
local notation "Z" => (Fin b → ℂ)
local notation "Y" => (Fin b → ℝ)

/-- Retain only the terms which invert the pair and fail the direct shift criterion. -/
def remainingTerms (C : DatumGramContour F a d hd) (hc : C.HasCorootChart)
    (L : Fin b → α) (g : Fin C.l → Z → ℂ) (j h : Fin b) (i : Fin C.l) : Z → ℂ :=
  if C.weylSlot hc i h < C.weylSlot hc i j ∧ ¬ AllowsPairShift L (C.weylSlot hc i) j h
  then g i else 0

theorem IsInversionNumerator.remaining (H : C.IsInversionNumerator hc g L R) (j h : Fin b) :
    C.IsInversionNumerator hc (C.remainingTerms hc L g j h) L (C.remainingTerms hc L R j h) := by
  obtain ⟨U, ho, hu, hr⟩ := H.1
  constructor
  · refine ⟨U, ho, hu, fun i => ?_⟩
    unfold remainingTerms
    split
    · exact hr i
    · exact ⟨differentiableOn_const _, fun _ _ _ => by simp⟩
  · intro T
    obtain ⟨A, N, ha, hn⟩ := H.2 T
    refine ⟨A, N, ha, fun s hs ht i => ?_⟩
    unfold remainingTerms
    split
    · exact hn s hs ht i
    · rw [Pi.zero_apply, norm_zero]
      positivity

/-- A single scalar coefficient suffices for the grouped shift by setting
all other coefficients equal to zero. -/
theorem planeEntry_mem_of_regular {G : Z → ℂ} (i : Fin C.l)
    (H : RegularOverBases (segment ℝ (B.realSlots 0) (B.realSlots y)) G)
    (hc : C.HasCorootChart) (hB : B.MatchesRanks d) {P : Prop} (hp : B.k = 1 → P)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) :
    B.planeEntry y (C.weylOrder hc i) (C.weightedPlaneKernel i B f y
      (fun v => G (B.planeParameter y v))) ∈ intervalGramSpan b P := by
  let T := fun k : Fin C.l => if k = i then G else 0
  have hr : C.HasRegularPlaneSegment T (0 : B.Centre) y := by
    apply HasRegularPlaneSegment.of_each
    intro k
    unfold T
    split
    · exact H
    · exact ⟨⟨univ, isOpen_univ, differentiableOn_const _, fun _ _ => mem_univ _⟩,
        0, 0, le_rfl, fun _ _ => by simp⟩
  have he : B.groupedEntry y (C.blockSum hc f T) = B.planeEntry y (C.weylOrder hc i)
      (C.weightedPlaneKernel i B f y (fun v => G (B.planeParameter y v))) := by
    funext p q
    simp [HeightIntervalChart.groupedEntry, groupedPlanePairing, HeightIntervalChart.planeEntry,
      blockSum, T, weightedPlaneKernel, ite_apply]
  rw [← he]
  exact hr.mem hc hB hp hf hs

/-- The change in the grouped integral on deleting every directly
shiftable term lies in the interval span. -/
theorem IsInversionNumerator.dominantEntry_sub_mem (H : C.IsInversionNumerator hc g L R)
    (hr : C.HasConeBounds hc R) (hB : B.MatchesRanks d) {P : Prop} (hp : B.k = 1 → P)
    (hz : IsDominantWall L j h (B.realSlots y))
    (hg : ∀ v, B.planeParameter y v j - B.planeParameter y v h = 1)
    (h0 : B.realSlots 0 = doubleOffsets j h)
    (ht : ∀ a l, j < a → a < l → B.realSlots y a - B.realSlots y l < 1)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) :
    C.dominantEntry hc L (fun i => completeInversionNumerator L (C.weylSlot hc i) (R i)) f j h B y -
      C.dominantEntry hc L (fun i => completeInversionNumerator L (C.weylSlot hc i)
        (C.remainingTerms hc L R j h i)) f j h B y ∈ intervalGramSpan b P := by
  have hy := B.planeParameter_re_realSlots y
  rw [H.dominantEntry_eq_sum hB hz hy hg hf hs,
    (H.remaining j h).dominantEntry_eq_sum hB hz hy hg hf hs, ← Finset.sum_sub_distrib]
  apply Submodule.sum_mem
  intro i hi
  have hw := (Finset.mem_filter.mp hi).2
  by_cases ha : AllowsPairShift L (C.weylSlot hc i) j h
  · have he : C.remainingTerms hc L R j h i = 0 := ite_eq_right (fun h => h.2 ha)
    rw [he]
    have hz' : inversionResidue L (C.weylSlot hc i) 0 j h = 0 := by
      funext s
      simp [inversionResidue]
    rw [hz']
    apply Submodule.sub_mem
    · apply planeEntry_mem_of_regular i _ hc hB hp hf hs
      rw [h0]
      exact (hr i).residue ha.centred (ha.crossing hz ht)
    · apply planeEntry_mem_of_regular (G := 0) i _ hc hB hp hf hs
      exact ⟨⟨univ, isOpen_univ, differentiableOn_const _, fun _ _ => mem_univ _⟩,
        0, 0, le_rfl, fun _ _ => by simp⟩
  · rw [show C.remainingTerms hc L R j h i = R i from ite_eq_left ⟨hw, ha⟩, sub_self]
    exact Submodule.zero_mem _

variable [CompactSpace (AdeleQuotient F)] {hb : 0 < b} {A η : ℝ} {X : ℕ → DatumCentreSpace d}
    {S : ∀ i, CuspidalOperatorRealization F (d i)} {v : (Fin b → ℝ) → (Fin b → ℝ) → ℂ}

/-- Replace the family in a jump on the very same crossing chart. -/
theorem IsPathJump.exists_remaining
    {k : ↥((datumSingletonChart d hb).joinTargets (sourceLabels S) j)}
    (H : C.IsPathJump hc g (D := datumSingletonChart d hb) (sourceLabels S) X S f A η j k v)
    (hg : C.IsInversionNumerator hc g (sourceLabels S) R) (hr : C.HasConeBounds hc R)
    (hX : (datumSingletonChart d hb).IsOrderedPath X A η)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) :
    ∃ w, C.IsPathJump hc (C.remainingTerms hc (sourceLabels S) g j k.val)
        (D := datumSingletonChart d hb) (sourceLabels S) X S f A η j k w ∧
      v - w ∈ intervalGramSpan b (HasCommonDatumClass F S) := by
  obtain ⟨u, c, r, M, D, y, i, σ, heq, he, hD, hJ, hC, had, hsep, rfl⟩ := H
  refine ⟨_, ⟨u, c, r, M, D, y, i, σ, heq, he, hD, hJ, hC, had, hsep, rfl⟩, ?_⟩
  let w := D.raiseCentre y i (1 / 2)
  obtain ⟨z, hz, hw⟩ := dominantWall_of_crossingChart hX M k.property he hC
  have hzw : D.realSlots w = z := funext fun a =>
    (D.planeParameter_re_realSlots w 0 a).symm.trans ((hw 0).1 a)
  have hwall : IsDominantWall (sourceLabels S) j k.val (D.realSlots w) := hzw.symm ▸ hz
  have hm (l) : D.m l = (if l = i then 1 else 0) + 1 := hJ.2.2.2.1 l
  have h0 := HeightIntervalChart.realSlots_zero_of_wall
    (show D.m i = 2 by rw [hm, ite_eq_left rfl]) (fun l hl => by rw [hm, ite_eq_right hl])
    (fun a l ha => (hD.2 a).symm.trans ((congrArg (sourceLabels S ∘ σ) ha).trans (hD.2 l))) hwall
  have ht := tail_gap_of_crossingChart M (HeightIntervalChart.mem_joinTargets.mp k.property).1 hC
  have hgap := fun v => (hw v).2
  rw [hg.complete.joinedBlockEntry_eq hz (fun v => (hw v).1) hc hb hgap,
    (hg.remaining j k.val).complete.joinedBlockEntry_eq hz (fun v => (hw v).1) hc hb hgap,
    ← smul_sub, ← smul_sub]
  apply Submodule.smul_mem
  apply Submodule.smul_mem
  exact hg.dominantEntry_sub_mem hr (D.matchesRanks_of_labels S hD)
    (D.commonDatumClass_of_labels S hD) hwall hgap h0 ht hf hs

end Langlands.Global.GeneralLinearResidual.DatumGramContour

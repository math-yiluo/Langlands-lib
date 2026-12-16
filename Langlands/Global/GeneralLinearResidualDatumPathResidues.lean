import Langlands.Global.GeneralLinearResidualDatumInitialPath
import Langlands.Global.GeneralLinearResidualDatumBaseChange

/-! # Residues along a path of singleton shifts -/
noncomputable section
open Langlands.Analysis MeasureTheory Set NumberField
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Langlands.Global.GeneralLinearResidual
variable {F : Type} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] {a : ℕ}
namespace DatumGramContour
variable {b : ℕ} {d : Fin b → ℕ}
    {hd : ∑ i, (d i + 1) = a + 1}
variable (C : DatumGramContour F a d hd) (hc : C.HasCorootChart)
    {D : HeightIntervalChart b} (g : Fin C.l → (Fin b → ℂ) → ℂ) (L : Fin D.k → PositiveRankCuspidalClass F)
    (X : ℕ → D.Centre) (S : ∀ i, CuspidalOperatorRealization F (d i)) (f : (Fin b → ℝ) → ℂ)
local notation "Y" => (Fin b → ℝ)

/-- Tube estimates along the path down to level zero and regularity on the
segment from there to the imaginary plane. -/
def HasPathTubeBounds (t : ℕ) : Prop :=
  segment ℝ 0 (X 0) ⊆ C.regularBases hc g L ∧
    ∀ j : Fin t, ∀ z ∈ segment ℝ (X j.val) (X (j.val + 1)), C.HasRealTubeBounds hc g L z

/-- A single jump recorded on the raised chart with the remaining intervals
in their original order. The base before raising retains the gap and cluster
bounds and the separation modulo half-integers. -/
def IsPathJump (A η : ℝ) (j : Fin D.k) (h : ↥(D.joinTargets L j)) (v : Y → Y → ℂ) : Prop :=
  ∃ (u : IntervalCentreEuclideanSpace D.m D.d) (c r : ℝ) (M : D.IsSingletonSegment (X j.val) u j c r)
      (B : HeightIntervalChart b) (y : B.Centre) (i : Fin B.k) (σ : Fin B.k → Fin D.k)
      (hr : D.d j = D.d h.val),
    X (j.val + 1) = D.segmentCentre (X j.val) u r ∧ B.HasDatumLabels S (L ∘ σ) ∧
    D.IsJoinBase (X j.val) j h.val B y i σ ∧
    D.IsCrossingChart (X j.val) M.hu hr c B (B.raiseCentre y i (1 / 2)) ∧
    B.IsAdmissibleCentre y j.val A η ∧ B.SeparatedModHalf y univ ∧
    v = C.joinedBlockEntry hc g f D j h.val B (B.raiseCentre y i (1 / 2))

variable {C hc g L X S f} {A η : ℝ} {t : ℕ}

private theorem path_step (hL : D.HasDatumLabels S L) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hs : HasCompactSupport f) (hX : D.IsSingletonPath X A η) (j : Fin D.k)
    (hm : D.m j = 1) (hother : ∃ h, h ≠ j)
    (H : ∀ z ∈ segment ℝ (X j.val) (X (j.val + 1)), C.HasRealTubeBounds hc g L z) :
    ∃ J : ↥(D.joinTargets L j) → Y → Y → ℂ,
      (∀ h, C.IsPathJump hc g L X S f A η j h (J h)) ∧
      D.groupedEntry (X (j.val + 1)) (C.blockSum hc f g) =
        D.groupedEntry (X j.val) (C.blockSum hc f g) + ∑ h, J h := by
  obtain ⟨u, c, r, M, he⟩ := hX.2 j hm hother
  have htubes : ∀ q ∈ Icc 0 r, C.HasRealTubeBounds hc g L (D.segmentCentre (X j.val) u q) := by
    intro q hq
    apply H
    rw [he, segment_eq_image']
    refine ⟨q / r, ⟨div_nonneg hq.1 M.hr.le, (div_le_one M.hr).mpr hq.2⟩, ?_⟩
    simp only [HeightIntervalChart.segmentCentre, add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ M.hr.ne']
  obtain ⟨B, y, i, σ, hB, hsum⟩ := singleton_shift_of_tubes M hL hf hs htubes
  refine ⟨fun h => C.joinedBlockEntry hc g f D j h.val (B h) ((B h).raiseCentre (y h) (i h) (1 / 2)),
    fun h => ?_, by rw [he]; exact hsum⟩
  obtain ⟨hlabel, hj, hcross⟩ := hB h
  exact ⟨u, c, r, M, B h, y h, i h, σ h, _, he, hlabel, hj, hcross,
    hj.admissible (hX.1 j.val).1, hj.separated M.hsep, rfl⟩

/-- Telescope the moving steps when the last equality with the imaginary
plane is known independently of any tube around that plane. -/
theorem groupedEntry_eq_path_residues_of_close (hL : D.HasDatumLabels S L) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hs : HasCompactSupport f) (hX : D.IsSingletonPath X A η) (ht : t < D.k)
    (hm : ∀ j : Fin t, D.m (j.castLE ht.le) = 1)
    (hclose : D.groupedEntry (X 0) (C.blockSum hc f g) = D.groupedEntry 0 (C.blockSum hc f g))
    (H : ∀ j : Fin t, ∀ z ∈ segment ℝ (X j.val) (X (j.val + 1)), C.HasRealTubeBounds hc g L z) :
    ∃ J : ∀ j : Fin t, ↥(D.joinTargets L (j.castLE ht.le)) → Y → Y → ℂ,
      (∀ j h, C.IsPathJump hc g L X S f A η (j.castLE ht.le) h (J j h)) ∧
      D.groupedEntry (X t) (C.blockSum hc f g) = D.groupedEntry 0 (C.blockSum hc f g) +
        ∑ j, ∑ h, J j h := by
  have hother (j : Fin t) : ∃ h, h ≠ j.castLE ht.le :=
    ⟨⟨t, ht⟩, fun he => j.isLt.ne (congrArg Fin.val he.symm)⟩
  choose J hj hstep using fun j : Fin t => path_step hL hf hs hX _ (hm j) (hother j) (H j)
  refine ⟨J, hj, ?_⟩
  let E (n : ℕ) := D.groupedEntry (X n) (C.blockSum hc f g)
  have htel : E t = E 0 + ∑ j : Fin t, (E (j.val + 1) - E j.val) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => E (i + 1) - E i), Finset.sum_range_sub, add_sub_cancel]
  refine htel.trans (congrArg₂ (· + ·) hclose ?_)
  refine Finset.sum_congr rfl fun j _ => ?_
  exact sub_eq_iff_eq_add'.mpr (hstep j)

/-- Move the singletons in the prefix into the cluster. The residue sum is
kept together, before any further motion of its joined intervals. -/
theorem groupedEntry_eq_path_residues (hL : D.HasDatumLabels S L) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hs : HasCompactSupport f) (hX : D.IsSingletonPath X A η) (ht : t < D.k)
    (hm : ∀ j : Fin t, D.m (j.castLE ht.le) = 1) (H : C.HasPathTubeBounds hc g L X t) :
    ∃ J : ∀ j : Fin t, ↥(D.joinTargets L (j.castLE ht.le)) → Y → Y → ℂ,
      (∀ j h, C.IsPathJump hc g L X S f A η (j.castLE ht.le) h (J j h)) ∧
      D.groupedEntry (X t) (C.blockSum hc f g) = D.groupedEntry 0 (C.blockSum hc f g) +
        ∑ j, ∑ h, J j h :=
  groupedEntry_eq_path_residues_of_close hL hf hs hX ht hm
    (groupedEntry_eq_of_regular_segment hL hf hs H.1) H.2

variable (C hc g L X S f) in
/-- Total jump for a prefix with a nonempty tail. Each later interval of
matching label occurs once for its moving singleton. -/
def IsPathResidueSum (A η : ℝ) (ht : t < D.k) (v : Y → Y → ℂ) : Prop :=
  ∃ J : ∀ j : Fin t, ↥(D.joinTargets L (j.castLE ht.le)) → Y → Y → ℂ,
    (∀ j h, C.IsPathJump hc g L X S f A η (j.castLE ht.le) h (J j h)) ∧ v = ∑ j, ∑ h, J j h

theorem IsPathResidueSum.eq_zero {ht : t < D.k} {v : Y → Y → ℂ}
    (H : C.IsPathResidueSum hc g L X S f A η ht v) (hinj : Function.Injective L) : v = 0 := by
  obtain ⟨J, _, rfl⟩ := H
  refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun h _ => ?_
  obtain ⟨hlt, he⟩ := HeightIntervalChart.mem_joinTargets.mp h.property
  exact (hlt.ne (hinj he)).elim

theorem isPathResidueSum_sub (hL : D.HasDatumLabels S L) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hs : HasCompactSupport f) (hX : D.IsSingletonPath X A η) (ht : t < D.k)
    (hm : ∀ j : Fin t, D.m (j.castLE ht.le) = 1) (H : C.HasPathTubeBounds hc g L X t) :
    C.IsPathResidueSum hc g L X S f A η ht
      (D.groupedEntry (X t) (C.blockSum hc f g) - D.groupedEntry 0 (C.blockSum hc f g)) := by
  obtain ⟨J, hj, he⟩ := groupedEntry_eq_path_residues hL hf hs hX ht hm H
  exact ⟨J, hj, sub_eq_iff_eq_add'.mpr he⟩

end DatumGramContour

open CuspidalPairPoles (IsTrivialOnSplitCentre)
open CuspidalPairFunctionalEquation (HasIrreducibleAdmissibleComponents)
variable (F)

/-- Once tube bounds hold on the singleton path, only the total residue sum
for repeated labels remains to be placed in the interval Gram span. -/
theorem HasHigherDatumContourExpansion.of_pathResidues
    (h : ∀ (b : ℕ) (d : Fin b → ℕ) (hd : ∑ i, (d i + 1) = a + 1)
      (S : ∀ i, CuspidalOperatorRealization F (d i)) (hb : 3 ≤ b),
      (∀ i, IsTrivialOnSplitCentre (S i)) → ∀ (Q : ∀ i, CuspidalSpectralPresentation.{0,0} (S i)),
      (∀ i, HasIrreducibleAdmissibleComponents (Q i)) →
      ∀ (φ : AdelicGL F (a + 1) → ℂ), IsCuspidalDatumSection d hd S φ →
      ∀ (f : (Fin b → ℝ) → ℂ), ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      ∀ (C : DatumGramContour F a d hd) (hc : C.HasCorootChart),
        ∃ (g : Fin C.l → (Fin b → ℂ) → ℂ) (A η : ℝ),
          (∀ i, C.HasBlockContinuation φ i (g i)) ∧ 0 < η ∧
          ∀ X : ℕ → DatumCentreSpace d, (datumSingletonChart d (by omega)).IsSingletonPath X A η →
            C.HasPathTubeBounds hc g (D := datumSingletonChart d (by omega)) (DatumGramContour.sourceLabels S) X
              (b - 1) ∧
            (¬ Function.Injective (DatumGramContour.sourceLabels S) → ∀ v,
              C.IsPathResidueSum hc g (D := datumSingletonChart d (by omega)) (DatumGramContour.sourceLabels S)
                X S f A η (show b - 1 < b by omega) v → v ∈ intervalGramSpan b (HasCommonDatumClass F S))) :
    HasHigherDatumContourExpansion F a := by
  apply HasHigherDatumContourExpansion.of_initialPath F (d := fun _ : Fin 0 => 0)
  intro b d hd S hb hS Q hQ φ hφ f hf hs C hc
  obtain ⟨g, A, η, hg, hη, H⟩ := h b d hd S hb hS Q hQ φ hφ f hf hs C hc
  refine ⟨g, A, η, hg, hη, fun X hX => ⟨b - 1, by omega, ?_⟩⟩
  obtain ⟨htubes, hsum⟩ := H X hX
  have hL : (datumSingletonChart d (by omega)).HasDatumLabels S (DatumGramContour.sourceLabels S) :=
    HeightIntervalChart.singleton_labels S _
  have hres := DatumGramContour.isPathResidueSum_sub hL hf hs hX
    (show b - 1 < b by omega) (fun _ => rfl) htubes
  apply (Submodule.sub_mem_iff_left _ (C.blockSum_zero_mem hc (by omega) (by omega) hf hs hg)).mp
  by_cases hinj : Function.Injective (DatumGramContour.sourceLabels S)
  · rw [hres.eq_zero hinj]
    exact Submodule.zero_mem _
  · exact hsum hinj _ hres

end Langlands.Global.GeneralLinearResidual

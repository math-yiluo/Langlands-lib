import Langlands.Global.GeneralLinearResidualDatumTubeShift
import Langlands.Global.GeneralLinearResidualDatumIntervalDescent

/-! # Changing the real base of a grouped entry -/
noncomputable section
open Langlands.Analysis MeasureTheory Set Submodule NumberField
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Langlands.Global.GeneralLinearResidual
variable {b : ℕ}
namespace HeightIntervalChart
variable (D : HeightIntervalChart b)

/-- One common choice of thresholds defines a convex region of bases. -/
theorem convex_admissibleCentres (t : ℕ) (R η : ℝ) :
    Convex ℝ {x : D.Centre | D.IsAdmissibleCentre x t R η} := by
  intro x hx y hy a c ha hc hac
  change D.IsAdmissibleCentre x t R η at hx
  change D.IsAdmissibleCentre y t R η at hy
  have hd (i h : Fin D.k) : (a • x + c • y).val i - (a • x + c • y).val h =
      a * (x.val i - x.val h) + c * (y.val i - y.val h) := by
    rw [mul_sub, mul_sub, ← add_sub_add_comm]
    rfl
  constructor
  · intro i h hih hi
    rw [hd]
    exact convex_Ioi R (hx.1 _ _ hih hi) (hy.1 _ _ hih hi) ha hc hac
  · intro i h hi hh
    rw [hd, abs_lt]
    exact convex_Ioo (-η) η (abs_lt.mp (hx.2 i h hi hh)) (abs_lt.mp (hy.2 i h hi hh)) ha hc hac

/-- A nontrivial segment is traversed at unit speed in the expanded Euclidean
coordinates. This also works when neither endpoint has separated slots. -/
theorem exists_segmentCentre {x y : D.Centre} (hne : x ≠ y) :
    ∃ (u : IntervalCentreEuclideanSpace D.m D.d) (r : ℝ), ‖u‖ = 1 ∧ 0 < r ∧
      D.segmentCentre x u r = y ∧ ∀ a ∈ Icc 0 r, D.segmentCentre x u a ∈ segment ℝ x y := by
  let e := intervalCentreEuclideanEquiv D.m D.d D.hm
  let v := e (y - x)
  have hv : v ≠ 0 := fun h => hne (sub_eq_zero.mp (e.map_eq_zero_iff.mp h)).symm
  have hr := norm_pos_iff.mpr hv
  let u := ‖v‖⁻¹ • v
  have he (a : ℝ) : D.segmentCentre x u a = x + (a / ‖v‖) • (y - x) := by
    rw [segmentCentre, show e.symm u = ‖v‖⁻¹ • (y - x) by
      rw [show u = ‖v‖⁻¹ • v from rfl, map_smul, show e.symm v = _ from e.symm_apply_apply _],
      smul_smul, div_eq_mul_inv]
  refine ⟨u, ‖v‖, ?_, hr, ?_, ?_⟩
  · rw [show u = ‖v‖⁻¹ • v from rfl, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le,
      inv_mul_cancel₀ hr.ne']
  · rw [he, div_self hr.ne', one_smul, add_sub_cancel]
  · intro a ha
    rw [segment_eq_image', he]
    exact ⟨_, ⟨div_nonneg ha.1 hr.le, (div_le_one hr).mpr ha.2⟩, rfl⟩

end HeightIntervalChart
namespace DatumGramContour
variable {F : Type} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
    {a : ℕ} {d : Fin b → ℕ} {hd : ∑ i, (d i + 1) = a + 1}
    (C : DatumGramContour F a d hd) (hc : C.HasCorootChart)
    {D : HeightIntervalChart b} (g : Fin C.l → (Fin b → ℂ) → ℂ) (L : Fin D.k → PositiveRankCuspidalClass F)

/-- Real bases carrying tube estimates with zero residual clearing orders. -/
def regularBases : Set D.Centre :=
  {x | C.HasRealTubeBounds hc g L x ∧
    ∀ p ∈ D.realPairs x L, D.alignedPoleOrder (D.floorTop x) p = 0}

variable {C hc g L} {S : ∀ i, CuspidalOperatorRealization F (d i)}
    {f : (Fin b → ℝ) → ℂ} {x y : D.Centre} {R η : ℝ} {t : ℕ}

theorem groupedEntry_eq_of_regular_segment (hL : D.HasDatumLabels S L)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f)
    (hseg : segment ℝ x y ⊆ C.regularBases hc g L) :
    D.groupedEntry y (C.blockSum hc f g) = D.groupedEntry x (C.blockSum hc f g) := by
  by_cases hne : x = y
  · rw [hne]
  obtain ⟨u, r, hu, hr, he, hi⟩ := D.exists_segmentCentre hne
  have heq := blockEntryAt_eq_of_locally_regular (C := C) (hc := hc) (x := x) (g := g)
    (D.matchesRanks_of_labels S hL) hu hf hs hr.le fun q hq =>
      (hseg (hi q hq)).1.regular hL (hseg (hi q hq)).2
  rw [← he]
  simpa only [blockEntryAt, HeightIntervalChart.segmentCentre, zero_smul, add_zero] using heq

/-- Estimates on the admissible region suffice for independence of the base. -/
theorem groupedEntry_eq_of_admissible (hL : D.HasDatumLabels S L)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f)
    (hR : ∀ i, (D.m i : ℝ) ≤ R) (hη : η ≤ 1)
    (hx : D.IsAdmissibleCentre x t R η) (hy : D.IsAdmissibleCentre y t R η)
    (H : ∀ z, D.IsAdmissibleCentre z t R η → C.HasRealTubeBounds hc g L z) :
    D.groupedEntry y (C.blockSum hc f g) = D.groupedEntry x (C.blockSum hc f g) := by
  apply groupedEntry_eq_of_regular_segment hL hf hs
  intro z hz
  have had : D.IsAdmissibleCentre z t R η := (D.convex_admissibleCentres t R η).segment_subset hx hy hz
  exact ⟨H z had, fun _ hp => had.no_pole hR hη hp⟩

/-- The half-step back to the inherited base only needs estimates along that
step, with no separation assumption on the intervening bases. -/
theorem groupedEntry_eq_half_step (hL : D.HasDatumLabels S L)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f)
    (hR : ∀ j, (D.m j : ℝ) + 1 / 2 ≤ R) (hη : η ≤ 1 / 2)
    (hx : D.IsAdmissibleCentre x t R η) (i : Fin D.k)
    (H : ∀ q ∈ Icc (0 : ℝ) (1 / 2), C.HasRealTubeBounds hc g L (D.raiseCentre x i q)) :
    D.groupedEntry (D.raiseCentre x i (1 / 2)) (C.blockSum hc f g) =
      D.groupedEntry x (C.blockSum hc f g) := by
  apply groupedEntry_eq_of_regular_segment hL hf hs
  rw [segment_eq_image']
  rintro _ ⟨q, hq, rfl⟩
  have hh : q * (1 / 2) ∈ Icc (0 : ℝ) (1 / 2) := by
    constructor <;> linarith [hq.1, hq.2]
  dsimp only
  rw [HeightIntervalChart.raiseCentre, add_sub_cancel_left, smul_smul]
  exact ⟨H _ hh, hx.no_pole_half_step hR hη i hh⟩

/-- A terminal grouped entry with small real spread may be evaluated on the
centred chart before using polynomial bounds on its coefficients. -/
theorem groupedEntry_mem_centredBlockSpan_of_tubes (hL : D.HasDatumLabels S L)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f)
    (hR : ∀ i, (D.m i : ℝ) ≤ R) (hη : η ≤ 1) (hpos : 0 < η)
    (hx : D.IsAdmissibleCentre x 0 R η)
    (H : ∀ z, D.IsAdmissibleCentre z 0 R η → C.HasRealTubeBounds hc g L z)
    (hg : ∀ i, IsPolynomiallyBoundedCoefficient (fun v => g i (D.planeParameter 0 v))) :
    D.groupedEntry x (C.blockSum hc f g) ∈ C.centredBlockSpan hc f D.k := by
  have hzero : D.IsAdmissibleCentre 0 0 R η := by
    refine ⟨fun i _ _ hi => (Nat.not_lt_zero i.val hi).elim, ?_⟩
    intro i j _ _
    simpa using hpos
  rw [groupedEntry_eq_of_admissible hL hf hs hR hη hzero hx H]
  exact groupedEntry_mem_centredBlockSpan (D.matchesRanks_of_labels S hL) hg

end DatumGramContour
end Langlands.Global.GeneralLinearResidual

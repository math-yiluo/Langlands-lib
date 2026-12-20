import Langlands.Global.GeneralLinearResidualDatumOuterGeometry
import Langlands.Global.GeneralLinearResidualDatumDominantEntries

/-! # Centring a residue on the ordered chamber -/
noncomputable section
open Langlands.Analysis MeasureTheory Set NumberField
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace Langlands.Global.GeneralLinearResidual.DatumGramContour
variable {F : Type} [Field F] [NumberField F] {a b : ℕ} {d : Fin b → ℕ}
    {hd : ∑ i, (d i + 1) = a + 1} {C : DatumGramContour F a d hd}
    {B : HeightIntervalChart b} {x y : B.Centre} {g G : Fin C.l → (Fin b → ℂ) → ℂ}
    {f : (Fin b → ℝ) → ℂ} {α : Type*} {L : Fin b → α} {j h : Fin b}
local notation "Z" => (Fin b → ℂ)

/-- Holomorphic coefficients of polynomial growth over the full closed
segment of real bases. The open set need not contain a uniform tube. -/
def HasRegularPlaneSegment (C : DatumGramContour F a d hd) (g : Fin C.l → Z → ℂ)
    {B : HeightIntervalChart b} (x y : B.Centre) : Prop :=
  ∃ (U : Set Z) (A : ℝ) (N : ℕ), IsOpen U ∧ 0 ≤ A ∧ (∀ i, DifferentiableOn ℂ (g i) U) ∧
    ∀ s : Z, (fun k => (s k).re) ∈ segment ℝ (B.realSlots x) (B.realSlots y) →
      s ∈ U ∧ ∀ i, ‖g i s‖ ≤ A * (1 + ‖s‖) ^ N

namespace HasRegularPlaneSegment

theorem entry_eq (H : C.HasRegularPlaneSegment g x y) (hc : C.HasCorootChart)
    (hB : B.MatchesRanks d) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) :
    B.groupedEntry y (C.blockSum hc f g) = B.groupedEntry x (C.blockSum hc f g) := by
  by_cases hne : x = y
  · rw [hne]
  obtain ⟨U, A, N, ho, ha, hg, hbound⟩ := H
  obtain ⟨u, r, hu, hr, he, hmem⟩ := B.exists_segmentCentre hne
  have hreg : C.HasRegularBlockStrip hc g x u 0 r := by
    apply HasRegularBlockStrip.of_holomorphic ho hg ha N
    intro w ζ hζ
    apply hbound
    have hre : (fun k => (B.lineParameter x u w ζ k).re) = B.realSlots (B.segmentCentre x u ζ.re) := by
      funext k
      have hh := B.perturbedLine_re x u w ζ 0 k
      simp only [HeightIntervalChart.perturbedLine, zero_smul, add_zero, Complex.zero_re, zero_mul] at hh
      exact hh.trans (B.planeParameter_re_realSlots _ _ k)
    rw [hre]
    exact B.realSlots_mem_segment (hmem ζ.re hζ)
  have h := hreg.entry_eq hB hu hr.le hf hs
  unfold HeightIntervalChart.segmentCentre at he
  simpa only [blockEntryAt, he, zero_smul, add_zero] using h

theorem left (H : C.HasRegularPlaneSegment g x y) (i : Fin C.l) :
    IsPolynomiallyBoundedCoefficient (fun v => g i (B.planeParameter x v)) := by
  obtain ⟨U, A, N, _, ha, hg, hbound⟩ := H
  have hmem (v) : (fun k => (B.planeParameter x v k).re) ∈ segment ℝ (B.realSlots x) (B.realSlots y) := by
    rw [funext (B.planeParameter_re_realSlots x v)]
    exact left_mem_segment ℝ _ _
  have hcont : Continuous (g i ∘ B.planeParameter x) :=
    (hg i).continuousOn.comp_continuous (B.continuous_planeParameter x) (fun v => (hbound _ (hmem v)).1)
  refine ⟨hcont.measurable, A * (1 + ‖B.planeParameter x 0‖) ^ N, N, by positivity, fun v => ?_⟩
  rw [mul_assoc, ← mul_pow]
  exact ((hbound _ (hmem v)).2 i).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (B.one_add_norm_planeParameter_le x v) N) ha)

theorem mem (H : C.HasRegularPlaneSegment g (0 : B.Centre) y) (hc : C.HasCorootChart)
    (hB : B.MatchesRanks d) {P : Prop} (hp : B.k = 1 → P)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) :
    B.groupedEntry y (C.blockSum hc f g) ∈ intervalGramSpan b P := by
  rw [H.entry_eq hc hB hf hs]
  let K := fun i => C.weightedPlaneKernel i B f 0 (fun v => g i (B.planeParameter 0 v))
  refine B.groupedPlanePairing_zero_mem hp Finset.univ (C.weylOrder hc) K ?_
    (fun _ _ => Filter.Eventually.of_forall fun _ => rfl)
  intro i _
  obtain ⟨hm, M, N, hM, hN⟩ := H.left i
  exact C.integrable_weightedPlaneKernel hf hs i B hB 0 hm.aestronglyMeasurable hM N hN

end HasRegularPlaneSegment

/-- The quotient by the remaining wall factors satisfies all regular
segment estimates when the two real planes lie in the ordered region. -/
theorem IsDominantNumerator.residue_segment (H : C.IsDominantNumerator g L G)
    (hx : InDominantResidueRegion j h (B.realSlots x)) (hy : InDominantResidueRegion j h (B.realSlots y)) :
    C.HasRegularPlaneSegment (fun i => dominantResidue L j h (G i)) x y := by
  obtain ⟨δ, hδ, hw⟩ := hx.segment_bounds hy L
  obtain ⟨U, ho, hU, hG⟩ := H.1
  obtain ⟨A, N, ha, hg⟩ := H.2 (‖B.realSlots x‖ + ‖B.realSlots y‖)
  let Q := dominantCofactor L j h
  have hd : Differentiable ℂ Q := by
    unfold Q dominantCofactor coordinateDifferenceProduct
    fun_prop
  refine ⟨U ∩ {s | Q s ≠ 0}, A / δ, N, ho.inter (isOpen_ne_fun hd.continuous continuous_const),
    by positivity, fun i => ?_, fun s hs => ?_⟩
  · change DifferentiableOn ℂ (G i / Q) (U ∩ {s | Q s ≠ 0})
    rw [div_eq_mul_inv]
    exact ((hG i).1.mono inter_subset_left).mul (hd.differentiableOn.inv (fun _ hs => hs.2))
  obtain ⟨hanti, hreal, hq⟩ := hw s hs
  refine ⟨⟨hU s hanti, norm_pos_iff.mp (hδ.trans_le hq)⟩, fun i => ?_⟩
  change ‖G i s / Q s‖ ≤ _
  rw [norm_div, div_mul_eq_mul_div]
  exact div_le_div₀ (by positivity) (hg s hanti hreal i) hδ hq

variable [CompactSpace (AdeleQuotient F)] {hc : C.HasCorootChart}
    {S : ∀ i, CuspidalOperatorRealization F (d i)} {A η : ℝ} {hb : 0 < b}
    {X : ℕ → DatumCentreSpace d} {v : (Fin b → ℝ) → (Fin b → ℝ) → ℂ}

/-- The jump joining the first and last singleton belongs to the interval
span regardless of any other repetitions among the labels. -/
theorem IsPathJump.mem_of_extremes
    {T : Fin b → PositiveRankCuspidalClass F}
    {k : ↥((datumSingletonChart d hb).joinTargets T j)}
    (H : C.IsPathJump hc g (D := datumSingletonChart d hb) T X S f A η j k v)
    (hg : C.IsDominantNumerator g T G)
    (hX : (datumSingletonChart d hb).IsOrderedPath X A η)
    (hj : ∀ a : Fin b, j ≤ a) (hh : ∀ a : Fin b, a ≤ k.val)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) :
    v ∈ intervalGramSpan b (HasCommonDatumClass F S) := by
  obtain ⟨u, c, r, M, D, y, i, σ, hr, he, hD, hJ, hC, _, _, rfl⟩ := H
  let w := D.raiseCentre y i (1 / 2)
  obtain ⟨z, hz, hw⟩ := dominantWall_of_crossingChart hX M k.property he hC
  have hzw : D.realSlots w = z := funext fun a =>
    (D.planeParameter_re_realSlots w 0 a).symm.trans ((hw 0).1 a)
  have hm (l) : D.m l = (if l = i then 1 else 0) + 1 := hJ.2.2.2.1 l
  have ho : StrictAnti (D.realSlots w) := hzw.symm ▸ hz.1
  have hgap : D.realSlots w j - D.realSlots w k.val = 1 := by rw [hzw]; exact hz.2.2.1
  have hx := HeightIntervalChart.dominantRegion_zero_of_double
    (show D.m i = 2 by rw [hm, ite_eq_left rfl]) (fun l hl => by rw [hm, ite_eq_right hl])
    ho hj hh hgap
  have hy := inDominantResidueRegion_of_extremes ho hj hh hgap
  rw [hg.joinedBlockEntry_eq hz (fun u => (hw u).1) hc hb (fun u => (hw u).2)]
  apply Submodule.smul_mem
  apply Submodule.smul_mem
  exact (hg.residue_segment hx hy).mem hc (D.matchesRanks_of_labels S hD)
    (D.commonDatumClass_of_labels S hD) hf hs

end Langlands.Global.GeneralLinearResidual.DatumGramContour

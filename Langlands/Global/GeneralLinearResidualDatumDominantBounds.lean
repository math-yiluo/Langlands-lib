import Langlands.Global.GeneralLinearResidualDatumOrderedPath

/-! # Clearing the difference-one factors on the ordered chamber -/
noncomputable section
open Filter Langlands.Analysis MeasureTheory NumberField Set
open scoped Topology
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Langlands.Global.GeneralLinearResidual
variable {b : ℕ} {d : Fin b → ℕ} {α : Type*}
local notation "Z" => (Fin b → ℂ)

/-- Ordered pairs of equally labelled source slots. -/
def dominantPairs (L : Fin b → α) : Finset (Fin b × Fin b) := by
  classical
  exact Finset.univ.filter fun p => p.1 < p.2 ∧ L p.1 = L p.2

@[simp] theorem mem_dominantPairs {L : Fin b → α} {p : Fin b × Fin b} :
    p ∈ dominantPairs L ↔ p.1 < p.2 ∧ L p.1 = L p.2 := by simp [dominantPairs]

theorem singleton_re (hb : 0 < b) (x : DatumCentreSpace d)
    (v : IntervalCentreEuclideanSpace (datumSingletonChart d hb).m (datumSingletonChart d hb).d)
    (i : Fin b) : ((datumSingletonChart d hb).planeParameter x v i).re = x.val i := by
  simp [HeightIntervalChart.planeParameter, datumSingletonChart, intervalArray, intervalExponent]
  rfl

theorem singleton_mem_alignedPairs (hb : 0 < b) (x : DatumCentreSpace d) (L : Fin b → α)
    (n : ℤ) (p : Fin b × Fin b) :
    let D := datumSingletonChart d hb
    p ∈ D.alignedPairs (D.floorTop x) (D.realPairs x L) n ↔
      p ∈ dominantPairs L ∧ x.val p.1 - x.val p.2 = n := by
  dsimp only
  refine (HeightIntervalChart.mem_alignedPairs_realPairs (D := datumSingletonChart d hb)
    (x := x) (L := L) 0 n p).trans ?_
  erw [singleton_re hb x, singleton_re hb x, mem_dominantPairs, and_assoc]
  rfl

private theorem ordered_neighbourhood {x : Fin b → ℝ} (hx : StrictAnti x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y : Fin b → ℝ, (∀ i, |y i - x i| < ε) →
      StrictAnti y ∧ ∀ i, |y i| ≤ ‖x‖ + 1 := by
  have he : ∀ᶠ y : Fin b → ℝ in 𝓝 x, ∀ i j, i < j → y j < y i := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i < j
    · have hh : ∀ᶠ y : Fin b → ℝ in 𝓝 x, y j < y i :=
        (isOpen_lt (continuous_apply j) (continuous_apply i)).mem_nhds (hx hij)
      exact hh.mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hij h).elim
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨min ε 1, lt_min hε one_pos, fun y hy => ⟨fun i j hij => ?_, fun i => ?_⟩⟩
  · apply h _ i j hij
    rw [dist_pi_lt_iff hε]
    exact fun k => (Real.dist_eq _ _).trans_lt (lt_min_iff.mp (hy k)).1
  · have hxi : |x i| ≤ ‖x‖ := norm_le_pi_norm x i
    rw [abs_le]
    constructor <;> linarith [abs_le.mp hxi, abs_lt.mp (lt_min_iff.mp (hy i)).2]

namespace DatumGramContour
variable {F : Type} [Field F] [NumberField F] {a : ℕ} {hd : ∑ i, (d i + 1) = a + 1}
    (C : DatumGramContour F a d hd) (g : Fin C.l → (Fin b → ℂ) → ℂ) (L : Fin b → α)

/-- Holomorphy after simultaneous clearing on a neighbourhood of the closed
ordered chamber, and polynomial growth on the chamber for bounded real parts.
There is no prescribed width beyond its boundary. -/
def HasDominantBounds : Prop :=
  let P := coordinateDifferenceProduct (dominantPairs L) 1
  ∃ (U : Set Z) (G : Fin C.l → Z → ℂ), IsOpen U ∧
    (∀ s : Z, Antitone (fun i => (s i).re) → s ∈ U) ∧
    (∀ i, DifferentiableOn ℂ (G i) U ∧ ∀ s ∈ U, P s ≠ 0 → G i s = P s * g i s) ∧
    ∀ R : ℝ, ∃ (A : ℝ) (N : ℕ), 0 ≤ A ∧ ∀ s : Z, Antitone (fun i => (s i).re) →
      (∀ i, |(s i).re| ≤ R) → ∀ i, ‖G i s‖ ≤ A * (1 + ‖s‖) ^ N

variable {C g L}

/-- Remove the factors bounded away from zero on a set of interest. The
resulting continuation is holomorphic on an open neighbourhood of that set. -/
theorem HasDominantBounds.cancel (H : C.HasDominantBounds g L) {J : Finset (Fin b × Fin b)}
    (hJ : J ⊆ dominantPairs L) {W : Set Z} {R δ : ℝ} (hδ : 0 < δ)
    (hW : ∀ s ∈ W, Antitone (fun i => (s i).re) ∧ (∀ i, |(s i).re| ≤ R) ∧
      ∀ p ∈ dominantPairs L \ J, δ ≤ ‖s p.1 - s p.2 - 1‖) :
    ∃ (V : Set Z) (B : Fin C.l → Z → ℂ) (A : ℝ) (N : ℕ), IsOpen V ∧ W ⊆ V ∧ 0 ≤ A ∧
      (∀ i, DifferentiableOn ℂ (B i) V ∧ ∀ s ∈ V, coordinateDifferenceProduct J 1 s ≠ 0 →
        B i s = coordinateDifferenceProduct J 1 s * g i s) ∧
      ∀ s ∈ W, ∀ i, ‖B i s‖ ≤ A * (1 + ‖s‖) ^ N := by
  obtain ⟨U, G, ho, hU, hdG, hbound⟩ := H
  obtain ⟨A, N, hA, hG⟩ := hbound R
  let K := dominantPairs L \ J
  let Q := coordinateDifferenceProduct K 1
  have hdQ : Differentiable ℂ Q := by
    unfold Q coordinateDifferenceProduct
    fun_prop
  have he (s : Z) : coordinateDifferenceProduct (dominantPairs L) 1 s =
      Q s * coordinateDifferenceProduct J 1 s := (Finset.prod_sdiff hJ).symm
  have hq (s) (hs : s ∈ W) : δ ^ K.card ≤ ‖Q s‖ := by
    rw [← Finset.prod_const]
    unfold Q coordinateDifferenceProduct
    rw [Complex.norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => hδ.le) ((hW s hs).2.2)
  refine ⟨U ∩ {s | Q s ≠ 0}, fun i s => G i s / Q s, A / δ ^ K.card, N,
    ho.inter (isOpen_ne_fun hdQ.continuous continuous_const), ?_, by positivity, ?_, ?_⟩
  · exact fun s hs => ⟨hU s (hW s hs).1, norm_pos_iff.mp ((pow_pos hδ _).trans_le (hq s hs))⟩
  · intro i
    have hdiff : DifferentiableOn ℂ (G i / Q) (U ∩ {s | Q s ≠ 0}) := by
      rw [div_eq_mul_inv]
      exact ((hdG i).1.mono inter_subset_left).mul
        (hdQ.differentiableOn.inv (fun _ hs => hs.2))
    refine ⟨hdiff, ?_⟩
    rintro s ⟨hs, hne⟩ hn
    change Q s ≠ 0 at hne
    dsimp only
    rw [(hdG i).2 s hs (by rw [he]; exact mul_ne_zero hne hn), he, mul_assoc, mul_div_cancel_left₀ _ hne]
  · intro s hs i
    rw [norm_div, div_mul_eq_mul_div]
    exact div_le_div₀ (by positivity) (hG s (hW s hs).1 (hW s hs).2.1 i) (by positivity) (hq s hs)

/-- At strictly decreasing real parts, no alignment of difference zero is
possible. The remaining factors needed for the tube are exactly the aligned
difference-one factors. -/
theorem HasDominantBounds.tube [CompactSpace (AdeleQuotient F)] (hc : C.HasCorootChart)
    {L : Fin b → PositiveRankCuspidalClass F} (H : C.HasDominantBounds g L)
    (hb : 0 < b) {x : DatumCentreSpace d} (hx : StrictAnti x.val) :
    C.HasRealTubeBounds hc g (D := datumSingletonChart d hb) L x := by
  let D := datumSingletonChart d hb
  let J := D.alignedPairs (D.floorTop x) (D.realPairs x L) 1
  have hJ : J ⊆ dominantPairs L := fun p hp => ((singleton_mem_alignedPairs hb x L 1 p).mp hp).1
  obtain ⟨ε, hε, horder⟩ := ordered_neighbourhood hx
  obtain ⟨δ, hδ, hgap⟩ := D.exists_realTube_gap L x {1}
  let W := D.realTube x (min ε δ)
  have hw (s : Z) (hs : s ∈ W) : Antitone (fun i => (s i).re) ∧
      (∀ i, |(s i).re| ≤ ‖x.val‖ + 1) ∧ ∀ p ∈ dominantPairs L \ J, δ ≤ ‖s p.1 - s p.2 - 1‖ := by
    have h := horder (fun i => (s i).re) fun i => by
      rw [← singleton_re hb x 0 i]
      exact (lt_min_iff.mp (hs i)).1
    refine ⟨h.1.antitone, h.2, fun p hp => ?_⟩
    obtain ⟨hp, hn⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hlt, he⟩ := mem_dominantPairs.mp hp
    simpa only [Int.cast_one] using hgap s (fun i => (lt_min_iff.mp (hs i)).2) 1
      (Finset.mem_singleton_self _) p hlt he hn
  obtain ⟨V, B, A, N, _, hV, hA, hdB, hB⟩ := H.cancel hJ hδ hw
  refine HasRealTubeBounds.of_cleared (lt_min hε hδ) hA N B (fun i => (hdB i).1.mono hV)
    (fun s hs hn i => (hdB i).2 s (hV hs) hn) (fun s hs _ => hB s hs) ?_
  intro p hp
  obtain ⟨hp, he⟩ := (singleton_mem_alignedPairs hb x L 0 p).mp hp
  rw [Int.cast_zero] at he
  exact ((hx (mem_dominantPairs.mp hp).1).ne (sub_eq_zero.mp he).symm).elim

/-- On a segment from the origin whose ordered same-label differences are at most half of
one, the cleared estimates imply a regular shift all the way to the boundary. -/
theorem HasDominantBounds.close (hc : C.HasCorootChart) (H : C.HasDominantBounds g L)
    (hb : 0 < b) {x : DatumCentreSpace d} (hx : Antitone x.val)
    (hgap : ∀ p ∈ dominantPairs L, x.val p.1 - x.val p.2 ≤ 1 / 2)
    {f : (Fin b → ℝ) → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) :
    (datumSingletonChart d hb).groupedEntry x (C.blockSum hc f g) =
      (datumSingletonChart d hb).groupedEntry 0 (C.blockSum hc f g) := by
  by_cases hne : 0 = x
  · subst x; rfl
  let D := datumSingletonChart d hb
  let W : Set Z := {s | (fun i => (s i).re) ∈ segment ℝ (0 : Fin b → ℝ) x.val}
  have hw (s : Z) (hs' : s ∈ W) : Antitone (fun i => (s i).re) ∧
      (∀ i, |(s i).re| ≤ ‖x.val‖) ∧ ∀ p ∈ dominantPairs L \ ∅, 1 / 2 ≤ ‖s p.1 - s p.2 - 1‖ := by
    obtain ⟨p, q, hp, hq, he, h⟩ := hs'
    have hq1 : q ≤ 1 := by linarith
    have hr (i) : (s i).re = q * x.val i := by simpa using congrFun h.symm i
    refine ⟨fun i j hij => ?_, fun i => ?_, fun a ha => ?_⟩
    · dsimp only
      rw [hr, hr]
      exact mul_le_mul_of_nonneg_left (hx hij) hq
    · rw [hr, abs_mul, abs_of_nonneg hq]
      exact (mul_le_of_le_one_left (abs_nonneg _) hq1).trans (norm_le_pi_norm x.val i)
    · apply le_trans _ (Complex.abs_re_le_norm _)
      rw [Complex.sub_re, Complex.one_re, Complex.sub_re, hr, hr, ← mul_sub]
      have hg := mul_le_mul_of_nonneg_left (hgap a (Finset.mem_sdiff.mp ha).1) hq
      exact le_abs.mpr (Or.inr (by linarith))
  obtain ⟨V, B, A, N, ho, hV, hA, hdB, hB⟩ :=
    H.cancel (Finset.empty_subset _) (show (0 : ℝ) < 1 / 2 by norm_num) hw
  have heq (i) (s) (h : s ∈ V) : g i s = B i s := by
    simpa [coordinateDifferenceProduct] using ((hdB i).2 s h (by simp [coordinateDifferenceProduct])).symm
  obtain ⟨u, r, hu, hr, hux, hmem⟩ := D.exists_segmentCentre (x := 0) (y := x) hne
  have hreg : C.HasRegularBlockStrip hc g (D := D) 0 u 0 r := by
    apply HasRegularBlockStrip.of_holomorphic ho (fun i => (hdB i).1.congr (heq i)) hA N
    intro w ζ hζ
    have hW : D.lineParameter 0 u w ζ ∈ W := by
      have hre (i : Fin b) : (D.lineParameter 0 u w ζ i).re = (D.segmentCentre 0 u ζ.re).val i := by
        have hh := D.perturbedLine_re 0 u w ζ 0 i
        simp only [HeightIntervalChart.perturbedLine, zero_smul, add_zero, Complex.zero_re, zero_mul] at hh
        exact hh.trans (singleton_re hb _ 0 i)
      obtain ⟨p, q, hp, hq, he, h⟩ := hmem ζ.re hζ
      refine ⟨p, q, hp, hq, he, ?_⟩
      exact funext fun i => (congrArg (fun z : D.Centre => z.val i) h).trans (hre i).symm
    refine ⟨hV hW, fun i => ?_⟩
    rw [heq i _ (hV hW)]
    exact hB _ hW i
  have he := hreg.entry_eq (HeightIntervalChart.datumSingletonChart_matches d hb) hu hr.le hf hs
  unfold HeightIntervalChart.segmentCentre at hux
  simpa only [blockEntryAt, hux, zero_smul, add_zero] using he

end DatumGramContour
end Langlands.Global.GeneralLinearResidual

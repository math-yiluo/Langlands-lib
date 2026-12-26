import Langlands.Endoscopy.Weighted.DensityCoupling

/-! # Joint measures for equal total masses -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace Langlands.Endoscopy.Weighted.Unramified

universe u v

namespace EqualMass

/-- The partial sums `a 0 + ⋯ + a (n - 1)`. -/
private def psum (a : ℕ → ℝ≥0∞) (n : ℕ) : ℝ≥0∞ := ∑ k ∈ Finset.range n, a k

/-- The `i`-th of the consecutive half-open intervals of lengths `a 0, a 1, …`
starting at `0`, written with `ENNReal.ofReal` so that it makes sense for every `i`. -/
private def cut (a : ℕ → ℝ≥0∞) (i : ℕ) : Set ℝ :=
  {t | 0 ≤ t ∧ psum a i ≤ ENNReal.ofReal t ∧ ENNReal.ofReal t < psum a (i + 1)}

private theorem psum_mono (a : ℕ → ℝ≥0∞) : Monotone (psum a) := fun _ _ h =>
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

private theorem measurableSet_cut (a : ℕ → ℝ≥0∞) (i : ℕ) : MeasurableSet (cut a i) :=
  (measurableSet_le measurable_const measurable_id).inter
    ((measurableSet_le measurable_const ENNReal.measurable_ofReal).inter
      (measurableSet_lt ENNReal.measurable_ofReal measurable_const))

private theorem pairwise_disjoint_cut (a : ℕ → ℝ≥0∞) : Pairwise (Function.onFun Disjoint (cut a)) := by
  have key : ∀ i j, i < j → Disjoint (cut a i) (cut a j) := by
    intro i j hij
    refine Set.disjoint_left.2 fun t hi hj => ?_
    exact absurd (hi.2.2.trans_le ((psum_mono a (Nat.succ_le_of_lt hij)).trans hj.2.1))
      (lt_irrefl _)
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h
  · exact (key j i h).symm

private theorem iUnion_cut (a : ℕ → ℝ≥0∞) :
    ⋃ i, cut a i = {t | 0 ≤ t ∧ ENNReal.ofReal t < ∑' k, a k} := by
  ext t
  simp only [mem_iUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨i, ht, -, hlt⟩
    exact ⟨ht, hlt.trans_le (ENNReal.sum_le_tsum _)⟩
  · rintro ⟨ht, hlt⟩
    rw [ENNReal.tsum_eq_iSup_nat] at hlt
    have hex : ∃ n, ENNReal.ofReal t < psum a n := lt_iSup_iff.1 hlt
    classical
    have hspec := Nat.find_spec hex
    have hne : Nat.find hex ≠ 0 := by
      intro h0
      rw [h0] at hspec
      simp [psum] at hspec
    obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hne
    refine ⟨i, ht, ?_, ?_⟩
    · have hmin := Nat.find_min hex (show i < Nat.find hex by omega)
      exact not_lt.1 hmin
    · rw [hi] at hspec
      exact hspec

private theorem psum_ne_top {a : ℕ → ℝ≥0∞} (ha : ∀ i, a i ≠ ∞) (n : ℕ) : psum a n ≠ ∞ :=
  ENNReal.sum_ne_top.2 fun i _ => ha i

private theorem volume_cut {a : ℕ → ℝ≥0∞} (ha : ∀ i, a i ≠ ∞) (i : ℕ) :
    volume (cut a i) = a i := by
  have h₀ := psum_ne_top ha i
  have h₁ := psum_ne_top ha (i + 1)
  have hcut : cut a i = Ico (psum a i).toReal (psum a (i + 1)).toReal := by
    ext t
    simp only [cut, mem_ofPred_eq, mem_Ico]
    constructor
    · rintro ⟨ht, hle, hlt⟩
      exact ⟨ENNReal.toReal_le_of_le_ofReal ht hle, (ENNReal.ofReal_lt_iff_lt_toReal ht h₁).1 hlt⟩
    · rintro ⟨hle, hlt⟩
      have ht : 0 ≤ t := ENNReal.toReal_nonneg.trans hle
      exact ⟨ht, (ENNReal.le_ofReal_iff_toReal_le h₀ ht).2 hle,
        (ENNReal.ofReal_lt_iff_lt_toReal ht h₁).2 hlt⟩
  have hsucc : psum a (i + 1) = psum a i + a i := Finset.sum_range_succ _ _
  rw [hcut, Real.volume_Ico, ← ENNReal.toReal_sub_of_le (psum_mono a (Nat.le_succ i)) h₁,
    ENNReal.ofReal_toReal (ENNReal.sub_ne_top h₁), hsucc, ENNReal.add_sub_cancel_left h₀]

/-- The overlaps of the interval of `a i` with the intervals of the `b j` have total
length `a i`, when both sequences have the same finite or infinite sum. -/
private theorem tsum_volume_inter {a b : ℕ → ℝ≥0∞} (ha : ∀ i, a i ≠ ∞)
    (h : ∑' k, a k = ∑' k, b k) (i : ℕ) :
    ∑' j, volume (cut a i ∩ cut b j) = a i := by
  rw [← measure_iUnion, ← inter_iUnion, inter_eq_left.2, volume_cut ha]
  · rw [iUnion_cut, ← h, ← iUnion_cut]
    exact subset_iUnion (cut a) i
  · exact fun j k hjk =>
      (pairwise_disjoint_cut b hjk).mono inter_subset_right inter_subset_right
  · exact fun j => (measurableSet_cut a i).inter (measurableSet_cut b j)

/-- The marginal computation, written for the first marginal. -/
private theorem tsum_weights (c : ℕ → ℕ → ℝ≥0∞) (a b m : ℕ → ℝ≥0∞)
    (hrow : ∀ i, ∑' j, c i j = a i) (hzero : ∀ i j, b j = 0 → c i j = 0)
    (ha : ∀ i, a i ≠ ∞) (hb : ∀ j, b j ≠ ∞) (hm : ∀ i, a i = 0 → m i = 0) :
    ∑' i, ∑' j, c i j * (a i)⁻¹ * (b j)⁻¹ * (m i * b j) = ∑' i, m i := by
  refine tsum_congr fun i => ?_
  have hterm : ∀ j, c i j * (a i)⁻¹ * (b j)⁻¹ * (m i * b j) = c i j * ((a i)⁻¹ * m i) := by
    intro j
    by_cases hbj : b j = 0
    · simp [hzero i j hbj]
    · calc c i j * (a i)⁻¹ * (b j)⁻¹ * (m i * b j)
          = c i j * ((a i)⁻¹ * m i) * ((b j)⁻¹ * b j) := by ring
        _ = c i j * ((a i)⁻¹ * m i) := by rw [ENNReal.inv_mul_cancel hbj (hb j), mul_one]
  rw [tsum_congr hterm, ENNReal.tsum_mul_right, hrow i]
  by_cases hai : a i = 0
  · simp [hm i hai]
  · rw [← mul_assoc, ENNReal.mul_inv_cancel hai (ha i), one_mul]

end EqualMass

open EqualMass in
/-- Two s-finite measures of equal total mass, finite or infinite, are the marginals
of a measure on the product. -/
theorem exists_joint_of_measure_univ_eq {X : Type u} [MeasurableSpace X] {Y : Type v}
    [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (h : μ univ = ν univ) : ∃ π : Measure (X × Y), Joint μ ν π := by
  set μs := sfiniteSeq μ
  set νs := sfiniteSeq ν
  set a : ℕ → ℝ≥0∞ := fun i => μs i univ
  set b : ℕ → ℝ≥0∞ := fun j => νs j univ
  have ha : ∀ i, a i ≠ ∞ := fun i => measure_ne_top _ _
  have hb : ∀ j, b j ≠ ∞ := fun j => measure_ne_top _ _
  have hμ : ∀ s, MeasurableSet s → μ s = ∑' i, μs i s := fun s hs => by
    conv_lhs => rw [← sum_sfiniteSeq μ]
    exact Measure.sum_apply _ hs
  have hν : ∀ t, MeasurableSet t → ν t = ∑' j, νs j t := fun t ht => by
    conv_lhs => rw [← sum_sfiniteSeq ν]
    exact Measure.sum_apply _ ht
  have hsum : ∑' i, a i = ∑' j, b j := by
    rw [← hμ univ MeasurableSet.univ, ← hν univ MeasurableSet.univ, h]
  set c : ℕ → ℕ → ℝ≥0∞ := fun i j => volume (cut a i ∩ cut b j)
  have hrow : ∀ i, ∑' j, c i j = a i := tsum_volume_inter ha hsum
  have hcol : ∀ j, ∑' i, c i j = b j := fun j => by
    simp only [c, inter_comm (cut a _)]
    exact tsum_volume_inter hb hsum.symm j
  have hzero_b : ∀ i j, b j = 0 → c i j = 0 := fun i j hbj =>
    measure_mono_null inter_subset_right ((volume_cut hb j).trans hbj)
  have hzero_a : ∀ i j, a i = 0 → c i j = 0 := fun i j hai =>
    measure_mono_null inter_subset_left ((volume_cut ha i).trans hai)
  set π : Measure (X × Y) := Measure.sum fun i => Measure.sum fun j =>
    (c i j * (a i)⁻¹ * (b j)⁻¹) • (μs i).prod (νs j)
  have hrect : ∀ s t, MeasurableSet s → MeasurableSet t →
      π (s ×ˢ t) = ∑' i, ∑' j, c i j * (a i)⁻¹ * (b j)⁻¹ * (μs i s * νs j t) := by
    intro s t hs ht
    rw [Measure.sum_apply _ (hs.prod ht)]
    refine tsum_congr fun i => ?_
    rw [Measure.sum_apply _ (hs.prod ht)]
    refine tsum_congr fun j => ?_
    rw [Measure.smul_apply, Measure.prod_prod, smul_eq_mul]
  refine ⟨π, ⟨measurable_fst, Measure.ext fun s hs => ?_⟩,
    ⟨measurable_snd, Measure.ext fun t ht => ?_⟩⟩
  · rw [Measure.map_apply measurable_fst hs, ← prod_univ, hrect s univ hs MeasurableSet.univ,
      hμ s hs]
    exact tsum_weights c a b (fun i => μs i s) hrow hzero_b ha hb
      (fun i hai => measure_mono_null (subset_univ s) hai)
  · rw [Measure.map_apply measurable_snd ht, ← univ_prod, hrect univ t MeasurableSet.univ ht,
      hν t ht, ENNReal.tsum_comm]
    have := tsum_weights (fun j i => c i j) b a (fun j => νs j t) hcol
      (fun j i hai => hzero_a i j hai) hb ha (fun j hbj => measure_mono_null (subset_univ t) hbj)
    rw [← this]
    refine tsum_congr fun j => tsum_congr fun i => ?_
    ring

/-- The equal mass coupling. -/
theorem equalMassJoint : EqualMassJointStatement.{u, v} :=
  fun μ ν _ _ h => exists_joint_of_measure_univ_eq μ ν h

end Langlands.Endoscopy.Weighted.Unramified

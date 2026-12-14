import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Langlands.Global.HermitianFrameComparison

/-! # Packing bounds for symmetric graph heights -/

noncomputable section

set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure Metric Module Set
open scoped ENNReal

namespace Langlands.Global.WeilSiegel

variable {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Volume packing at arbitrary separation, also for zero-dimensional spaces. -/
theorem card_le_of_height_separation (s : Finset I) (p : I → E) {δ R : ℝ}
    (hδ : 0 < δ) (hR : δ ≤ R) (hp : ∀ i ∈ s, ‖p i‖ ≤ R)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ ‖p i - p j‖) :
    (s.card : ℝ) ≤ (3 * (R / δ)) ^ finrank ℝ E := by
  borelize E
  let μ : Measure E := Measure.addHaar
  have hd : 0 < δ / 2 := half_pos hδ
  have hr : 0 < 3 * (R / δ) := by have := hδ.trans_le hR; positivity
  have disj : (s : Set I).PairwiseDisjoint (fun i => ball (p i) (δ / 2)) := by
    intro i hi j hj hij
    apply ball_disjoint_ball
    rw [dist_eq_norm, add_halves]
    exact hsep i hi j hj hij
  have sub : (⋃ i ∈ s, ball (p i) (δ / 2)) ⊆ ball 0 (3 * (R / δ) * (δ / 2)) := by
    refine iUnion₂_subset fun i hi => ball_subset_ball' ?_
    rw [dist_zero_right, show 3 * (R / δ) * (δ / 2) = 3 * R / 2 by field_simp]
    linarith [hp i hi]
  have h := measure_mono (μ := μ) sub
  rw [measure_biUnion_finset disj (fun _ _ => measurableSet_ball),
    μ.addHaar_ball_mul_of_pos _ hr] at h
  simp only [μ.addHaar_ball_center, Finset.sum_const, nsmul_eq_mul] at h
  have h' := (ENNReal.mul_le_mul_iff_left (measure_ball_pos μ 0 hd).ne'
    measure_ball_lt_top.ne).mp h
  simpa using ENNReal.toReal_le_of_le_ofReal (pow_nonneg hr.le _) h'

/-- Pairs of bounded height satisfying the given incidence condition. -/
def relatedPairs (s : Finset I) (rel : I → I → Prop) [DecidableRel rel] : Finset (I × I) :=
  (s ×ˢ s).filter fun z => rel z.1 z.2

/-- Count exceptional first coordinates by switching the two coordinates. -/
theorem card_relatedPairs_le (s t : Finset I) (rel : I → I → Prop) [DecidableRel rel]
    (ht : t ⊆ s) (hsymm : ∀ x ∈ s, ∀ y ∈ s, rel x y → rel y x)
    {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hall : ∀ x ∈ s, ((s.filter (rel x)).card : ℝ) ≤ B)
    (hgood : ∀ x ∈ s, (∀ y ∈ t, ¬ rel x y) → ((s.filter (rel x)).card : ℝ) ≤ D) :
    ((relatedPairs s rel).card : ℝ) ≤ t.card * B ^ 2 + s.card * D := by
  classical
  let e := t.biUnion fun y => s.filter (rel y)
  have he : e ⊆ s := by
    intro x hx
    obtain ⟨y, _, hy⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp hy).1
  have hc : (e.card : ℝ) ≤ t.card * B := by
    calc
      _ ≤ ((∑ y ∈ t, (s.filter (rel y)).card : ℕ) : ℝ) :=
        Nat.cast_le.mpr Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ t, B := by
        rw [Nat.cast_sum]
        exact Finset.sum_le_sum fun y hy => hall y (ht hy)
      _ = _ := by simp
  have eq : (relatedPairs s rel).card = ∑ x ∈ s, (s.filter (rel x)).card := by
    simp only [relatedPairs, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
  rw [eq, Nat.cast_sum, ← Finset.sum_sdiff he, add_comm]
  apply add_le_add
  · calc
      _ ≤ ∑ _x ∈ e, B := Finset.sum_le_sum fun x hx => hall x (he hx)
      _ = (e.card : ℝ) * B := by simp
      _ ≤ t.card * B * B := mul_le_mul_of_nonneg_right hc hB
      _ = _ := by ring
  · calc
      _ ≤ ∑ _x ∈ s \ e, D := by
        apply Finset.sum_le_sum
        intro x hx
        obtain ⟨hx, hxe⟩ := Finset.mem_sdiff.mp hx
        apply hgood x hx
        intro y hy hxy
        exact hxe (Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_filter.mpr
          ⟨hx, hsymm x hx y (ht hy) hxy⟩⟩)
      _ = ((s \ e).card : ℝ) * D := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
        (Finset.card_le_card Finset.sdiff_subset)) hD

theorem card_le_of_subspace_separation (s : Finset I) (p : I → E)
    (W : Submodule ℝ E) {n : ℕ} (hn : finrank ℝ W ≤ n)
    (hw : ∀ i ∈ s, p i ∈ W) {δ R : ℝ} (hδ : 0 < δ) (hR : δ ≤ R)
    (hp : ∀ i ∈ s, ‖p i‖ ≤ R)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ ‖p i - p j‖) :
    (s.card : ℝ) ≤ (3 * (R / δ)) ^ n := by
  classical
  let q : I → W := fun i => if hi : i ∈ s then ⟨p i, hw i hi⟩ else 0
  have hq (i) (hi : i ∈ s) : (q i : E) = p i := by simp [q, hi]
  refine (card_le_of_height_separation s q hδ hR ?_ ?_).trans
    (pow_le_pow_right₀ ?_ hn)
  · intro i hi
    change ‖(q i : E)‖ ≤ R
    rw [hq i hi]
    exact hp i hi
  · intro i hi j hj hij
    change δ ≤ ‖(q i : E) - (q j : E)‖
    rw [hq i hi, hq j hj]
    exact hsep i hi j hj hij
  · linarith [(one_le_div hδ).mpr hR]

/-- In ambient dimension `2*n`, fibers of dimension at most `n` give a saving
over the naive exponent `9*n` at radius `δ*r^3`. A close pair in a fiber must
give an incidence with a point of the smaller set at radius `δ*r`. -/
theorem card_relatedPairs_height (s t : Finset I) (rel : I → I → Prop) [DecidableRel rel]
    (p : I → E) (W : I → Submodule ℝ E) {n : ℕ} (hdim : finrank ℝ E = 2 * n)
    (hd : ∀ x ∈ s, finrank ℝ (W x) ≤ n)
    (hw : ∀ x ∈ s, ∀ y ∈ s, rel x y → p y ∈ W x)
    (ht : t ⊆ s) (hsymm : ∀ x ∈ s, ∀ y ∈ s, rel x y → rel y x)
    {δ r : ℝ} (hδ : 0 < δ) (hr : 1 ≤ r)
    (hs : ∀ i ∈ s, ‖p i‖ ≤ δ * r ^ 3) (hst : ∀ i ∈ t, ‖p i‖ ≤ δ * r)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ ‖p i - p j‖)
    (hclose : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, rel x y → rel x z → y ≠ z →
      ‖p y - p z‖ < δ * r → ∃ w ∈ t, rel x w) :
    ((relatedPairs s rel).card : ℝ) ≤
      (3 ^ (4 * n) + 3 ^ (3 * n)) * r ^ (8 * n) := by
  have hr' : 0 < r := by linarith
  have h₁ : δ ≤ δ * r := le_mul_of_one_le_right hδ.le hr
  have h₃ : δ * r ≤ δ * r ^ 3 :=
    mul_le_mul_of_nonneg_left (le_self_pow₀ hr (by decide)) hδ.le
  have cs := card_le_of_height_separation s p hδ (h₁.trans h₃) hs hsep
  have ct := card_le_of_height_separation t p hδ h₁ hst
    (fun i hi j hj => hsep i (ht hi) j (ht hj))
  rw [hdim, mul_div_cancel_left₀ _ hδ.ne'] at cs ct
  have fiber (x) (hx : x ∈ s) {d : ℝ} (hd₀ : 0 < d) (hd₁ : d ≤ δ * r ^ 3)
      (h : ∀ y ∈ s, ∀ z ∈ s, rel x y → rel x z → y ≠ z → d ≤ ‖p y - p z‖) :
      ((s.filter (rel x)).card : ℝ) ≤ (3 * (δ * r ^ 3 / d)) ^ n := by
    apply card_le_of_subspace_separation _ p (W x) (hd x hx) _ hd₀ hd₁
    · exact fun i hi => hs i (Finset.mem_filter.mp hi).1
    · intro i hi j hj
      obtain ⟨hi, hxi⟩ := Finset.mem_filter.mp hi
      obtain ⟨hj, hxj⟩ := Finset.mem_filter.mp hj
      exact h i hi j hj hxi hxj
    · exact fun i hi => (Finset.mem_filter.mp hi).elim (hw x hx i)
  have hall (x) (hx : x ∈ s) : ((s.filter (rel x)).card : ℝ) ≤ (3 * r ^ 3) ^ n := by
    simpa only [mul_div_cancel_left₀ _ hδ.ne'] using fiber x hx hδ (h₁.trans h₃)
      (fun i hi j hj _ _ => hsep i hi j hj)
  have hgood (x) (hx : x ∈ s) (h : ∀ y ∈ t, ¬ rel x y) :
      ((s.filter (rel x)).card : ℝ) ≤ (3 * r ^ 2) ^ n := by
    rw [← show δ * r ^ 3 / (δ * r) = r ^ 2 by field_simp]
    apply fiber x hx (hδ.trans_le h₁) h₃
    intro y hy z hz hxy hxz hyz
    by_contra! hlt
    obtain ⟨w, hw', hxw⟩ := hclose x hx y hy z hz hxy hxz hyz hlt
    exact h w hw' hxw
  refine (card_relatedPairs_le s t rel ht hsymm (by positivity) (by positivity)
    hall hgood).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_right ct (by positivity))
    (mul_le_mul_of_nonneg_right cs (by positivity))).trans_eq ?_
  simp only [mul_pow, pow_mul']
  ring

end Langlands.Global.WeilSiegel

import Langlands.GroupScheme.MatrixRepresentation.FiniteFieldHilbertMumford.RationalWeightMinimum

/-! # Rational least-norm points for a sum of squares of rational rows -/

noncomputable section

open Set

namespace Langlands.Analysis

variable {ι κ J : Type*} [Fintype ι] [Fintype κ]

/-- The first coordinates are the original vector. The remaining coordinates are
the values of the additional rational rows. -/
def weightMetricVector (A : κ → ι → ℚ) (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ (ι ⊕ κ) :=
  WithLp.toLp 2 (Sum.elim (fun i => x i) (fun k => rationalWeight (A k) x))

private def firstCoordinates (y : EuclideanSpace ℝ (ι ⊕ κ)) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i => y (.inl i))

omit [Fintype κ] in
private theorem firstCoordinates_weightMetricVector (A : κ → ι → ℚ)
    (x : EuclideanSpace ℝ ι) : firstCoordinates (weightMetricVector A x) = x := rfl

private def extendedRows [DecidableEq κ] (A : κ → ι → ℚ) (w : J → ι → ℚ) :
    J ⊕ (κ ⊕ κ) → ι ⊕ κ → ℚ :=
  let graphRow (k : κ) := Sum.elim (fun i => -A k i) (fun l => if l = k then 1 else 0)
  Sum.elim (fun j => Sum.elim (w j) (fun _ => 0))
    (Sum.elim graphRow (fun k z => -graphRow k z))

private theorem mem_extended_weightRegion_iff [DecidableEq κ]
    (A : κ → ι → ℚ) (w : J → ι → ℚ) (b : J → ℚ)
    (y : EuclideanSpace ℝ (ι ⊕ κ)) :
    y ∈ weightRegion (rationalWeight ∘ extendedRows A w)
        (Sum.elim (fun j => (b j : ℝ)) (fun _ => 0)) ↔
      firstCoordinates y ∈ weightRegion (rationalWeight ∘ w) (fun j => (b j : ℝ)) ∧
      y = weightMetricVector A (firstCoordinates y) := by
  have hleft (j : J) :
      rationalWeight (extendedRows A w (.inl j)) y = rationalWeight (w j) (firstCoordinates y) := by
    simp [rationalWeight_apply, Fintype.sum_sum_type, extendedRows, firstCoordinates]
  have hright (k : κ) :
      rationalWeight (extendedRows A w (.inr (.inl k))) y =
        y (.inr k) - rationalWeight (A k) (firstCoordinates y) := by
    have hsingle : ∑ l : κ, (↑(if l = k then 1 else 0 : ℚ) : ℝ) * y (.inr l) = y (.inr k) := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hl
        simp [hl]
      · simp
    simp only [rationalWeight_apply, Fintype.sum_sum_type, extendedRows, Sum.elim_inr,
      Sum.elim_inl, Rat.cast_neg, neg_mul, hsingle]
    rw [Finset.sum_neg_distrib, sub_eq_add_neg, add_comm]
    rfl
  have hneg (k : κ) :
      rationalWeight (extendedRows A w (.inr (.inr k))) y =
        -(y (.inr k) - rationalWeight (A k) (firstCoordinates y)) := by
    rw [← hright, rationalWeight_apply, rationalWeight_apply, ← Finset.sum_neg_distrib]
    simp [extendedRows]
  constructor
  · intro h
    refine ⟨fun j => ?_, ?_⟩
    · have h' := h (.inl j)
      change (b j : ℝ) ≤ rationalWeight (extendedRows A w (.inl j)) y at h'
      rwa [hleft] at h'
    · ext i
      rcases i with i | k
      · rfl
      · have hk := h (.inr (.inl k))
        have hk' := h (.inr (.inr k))
        change 0 ≤ rationalWeight (extendedRows A w (.inr (.inl k))) y at hk
        change 0 ≤ rationalWeight (extendedRows A w (.inr (.inr k))) y at hk'
        rw [hright] at hk
        rw [hneg] at hk'
        change y (.inr k) = rationalWeight (A k) (firstCoordinates y)
        linarith
  · rintro ⟨h, hy⟩ (j | k | k)
    · change (b j : ℝ) ≤ rationalWeight (extendedRows A w (.inl j)) y
      rw [hleft]
      exact h j
    · change 0 ≤ rationalWeight (extendedRows A w (.inr (.inl k))) y
      rw [hright]
      have hk : y (.inr k) = rationalWeight (A k) (firstCoordinates y) :=
        congrArg (fun z : EuclideanSpace ℝ (ι ⊕ κ) => z (.inr k)) hy
      rw [hk, sub_self]
    · change 0 ≤ rationalWeight (extendedRows A w (.inr (.inr k))) y
      rw [hneg]
      have hk : y (.inr k) = rationalWeight (A k) (firstCoordinates y) :=
        congrArg (fun z : EuclideanSpace ℝ (ι ⊕ κ) => z (.inr k)) hy
      rw [hk, sub_self, neg_zero]

/-- The weight bounds have a unique least-norm feasible vector for the norm
from the original and additional rational rows. Its coordinates are rational. -/
theorem exists_rat_leastNorm_weightMetric [Finite J]
    (A : κ → ι → ℚ) (w : J → ι → ℚ) (b : J → ℚ)
    (hne : (weightRegion (rationalWeight ∘ w) (fun j => (b j : ℝ))).Nonempty) :
    ∃ q : ι → ℚ,
      realWeightCoordinates q ∈ weightRegion (rationalWeight ∘ w) (fun j => (b j : ℝ)) ∧
      ∀ x ∈ weightRegion (rationalWeight ∘ w) (fun j => (b j : ℝ)),
        ‖weightMetricVector A (realWeightCoordinates q)‖ ≤ ‖weightMetricVector A x‖ ∧
        (‖weightMetricVector A (realWeightCoordinates q)‖ = ‖weightMetricVector A x‖ →
          x = realWeightCoordinates q) := by
  classical
  let b' : J ⊕ (κ ⊕ κ) → ℚ := Sum.elim b (fun _ => 0)
  let R := weightRegion (rationalWeight ∘ extendedRows A w) (fun j => (b' j : ℝ))
  have hb' : (fun j => (b' j : ℝ)) = Sum.elim (fun j => (b j : ℝ)) (fun _ => 0) := by
    funext j
    cases j <;> simp [b']
  have hmem (y : EuclideanSpace ℝ (ι ⊕ κ)) :
      y ∈ R ↔ firstCoordinates y ∈ weightRegion (rationalWeight ∘ w) (fun j => (b j : ℝ)) ∧
        y = weightMetricVector A (firstCoordinates y) := by
    change y ∈ weightRegion (rationalWeight ∘ extendedRows A w) (fun j => (b' j : ℝ)) ↔ _
    rw [hb', mem_extended_weightRegion_iff]
  have hlift {x : EuclideanSpace ℝ ι}
      (hx : x ∈ weightRegion (rationalWeight ∘ w) (fun j => (b j : ℝ))) :
      weightMetricVector A x ∈ R := by
    rw [hmem, firstCoordinates_weightMetricVector]
    exact ⟨hx, rfl⟩
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, ⟨hy, hmin⟩, huniq⟩ :=
    existsUnique_leastNorm_weightRegion _ _ (show R.Nonempty from ⟨_, hlift hx⟩)
  obtain ⟨p, hp⟩ :=
    exists_rat_coordinates_of_leastNorm_weightRegion (extendedRows A w) b' hy hmin
  let q (i : ι) := p (Sum.inl i)
  obtain ⟨hq, hgraph⟩ := (hmem y).mp hy
  have hq' : firstCoordinates y = realWeightCoordinates q := by rw [← hp]; rfl
  rw [hq'] at hq hgraph
  refine ⟨q, hq, fun x hx => ⟨?_, ?_⟩⟩
  · rw [← hgraph]
    exact hmin _ (hlift hx)
  · intro he
    have h := huniq (weightMetricVector A x) ⟨hlift hx, fun z hz => by
      rw [← he, ← hgraph]
      exact hmin z hz⟩
    rw [hgraph] at h
    exact (firstCoordinates_weightMetricVector A x).symm.trans
      ((congrArg firstCoordinates h).trans (firstCoordinates_weightMetricVector A _))

end Langlands.Analysis

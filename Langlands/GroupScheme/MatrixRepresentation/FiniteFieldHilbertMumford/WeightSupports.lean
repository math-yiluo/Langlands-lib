import Langlands.GroupScheme.MatrixRepresentation.FiniteFieldHilbertMumford.WeightMetric
import Mathlib.Data.Fintype.Lattice

/-! # A least-norm point across feasible weight supports -/

noncomputable section

open Set

namespace Langlands.Analysis

set_option maxHeartbeats 1000000

variable {ι κ J : Type*} [Fintype ι] [Fintype κ] [Finite J]

/-- Each weight belonging to the support is at least one. -/
def weightSupportRegion (w : J → ι → ℚ) (s : Finset J) : Set (EuclideanSpace ℝ ι) :=
  weightRegion (fun j : {i // i ∈ s} => rationalWeight (w j.val)) (fun _ => 1)

private theorem exists_rat_leastNorm_weightSupport (A : κ → ι → ℚ) (w : J → ι → ℚ)
    (s : Finset J) (hne : (weightSupportRegion w s).Nonempty) :
    ∃ q : ι → ℚ, realWeightCoordinates q ∈ weightSupportRegion w s ∧
      ∀ x ∈ weightSupportRegion w s,
        ‖weightMetricVector A (realWeightCoordinates q)‖ ≤ ‖weightMetricVector A x‖ ∧
        (‖weightMetricVector A (realWeightCoordinates q)‖ = ‖weightMetricVector A x‖ →
          x = realWeightCoordinates q) := by
  let rows (j : {i : J // i ∈ s}) := w j.val
  have hne' : (weightRegion (rationalWeight ∘ rows) (fun _ => ((1 : ℚ) : ℝ))).Nonempty := by
    simpa only [Rat.cast_one, weightSupportRegion, Function.comp_def, rows] using hne
  simpa only [Rat.cast_one, weightSupportRegion, Function.comp_def, rows] using
    exists_rat_leastNorm_weightMetric A rows (fun _ => 1) hne'

/-- If some allowed support has a strictly positive direction, the attainable
normalized norm has a minimum with rational coordinates. The minimizer within
the selected support is unique. -/
theorem exists_rat_leastNorm_weightSupports
    (A : κ → ι → ℚ) (w : J → ι → ℚ) (S : Set (Finset J))
    (hne : ∃ s ∈ S, ∃ x : EuclideanSpace ℝ ι, ∀ j ∈ s, 0 < rationalWeight (w j) x) :
    ∃ s ∈ S, ∃ q : ι → ℚ,
      realWeightCoordinates q ∈ weightSupportRegion w s ∧
      (∀ s' ∈ S, ∀ x ∈ weightSupportRegion w s',
        ‖weightMetricVector A (realWeightCoordinates q)‖ ≤ ‖weightMetricVector A x‖) ∧
      ∀ x ∈ weightSupportRegion w s,
        ‖weightMetricVector A (realWeightCoordinates q)‖ = ‖weightMetricVector A x‖ →
        x = realWeightCoordinates q := by
  classical
  let F := {s : Finset J // s ∈ S ∧ (weightSupportRegion w s).Nonempty}
  have : Nonempty F := by
    obtain ⟨s, hs, x, hx⟩ := hne
    let _ := Fintype.ofFinite {j : J // j ∈ s}
    have hs' : (weightSupportRegion w s).Nonempty :=
      weightRegion_nonempty_of_positive (fun j : {i : J // i ∈ s} => rationalWeight (w j.val))
        (x := x) (fun j => hx j.val j.property)
    exact ⟨⟨s, hs, hs'⟩⟩
  choose q hq hmin using fun s : F =>
    exists_rat_leastNorm_weightSupport A w s.val s.property.2
  obtain ⟨s, hs⟩ := Finite.exists_min (fun s : F => ‖weightMetricVector A (realWeightCoordinates (q s))‖)
  refine ⟨s.val, s.property.1, q s, hq s, ?_, ?_⟩
  · intro s' hs' x hx
    let t : F := ⟨s', hs', ⟨x, hx⟩⟩
    exact (hs t).trans (hmin t x hx).1
  · intro x hx h
    exact (hmin s x hx).2 h

/-- Clear the denominators of the coordinates with one positive scalar. -/
theorem exists_integral_multiple_weightCoordinates (q : ι → ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∃ z : ι → ℤ,
      realWeightCoordinates (fun i => (z i : ℚ)) = (d : ℝ) • realWeightCoordinates q := by
  classical
  let d := ∏ i : ι, (q i).den
  have hd : 0 < d := Finset.prod_pos fun i _ => (q i).pos
  have hdvd (i : ι) : (q i).den ∣ d := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  choose m hm using hdvd
  let z (i : ι) : ℤ := (q i).num * m i
  refine ⟨d, hd, z, ?_⟩
  ext i
  change ((z i : ℚ) : ℝ) = (d : ℝ) * (q i : ℝ)
  have hz : (z i : ℚ) = (d : ℚ) * q i := by
    have hden : ((q i).den : ℚ) ≠ 0 := by exact_mod_cast (q i).den_nz
    have hmul : ((q i).den : ℚ) * q i = (q i).num := by
      calc
        _ = ((q i).den : ℚ) * ((q i).num / ((q i).den : ℚ)) :=
          congrArg (fun r : ℚ => ((q i).den : ℚ) * r) (Rat.num_div_den (q i)).symm
        _ = _ := by field_simp
    calc
      (z i : ℚ) = ((q i).num : ℚ) * m i := by simp [z]
      _ = (((q i).den : ℚ) * m i) * q i := by rw [← hmul]; ring
      _ = (d : ℚ) * q i := by rw [hm i, Nat.cast_mul]
  exact_mod_cast hz

omit [Fintype κ] in
private theorem weightMetricVector_smul (A : κ → ι → ℚ) (a : ℝ) (x : EuclideanSpace ℝ ι) :
    weightMetricVector A (a • x) = a • weightMetricVector A x := by
  ext i
  cases i <;> simp [weightMetricVector, PiLp.smul_apply, map_smul]

/-- Clearing the denominators of a globally shortest normalized direction
gives an integral direction at a positive weight bound. At that bound and
length there is at most one integral direction in each allowed support. -/
theorem exists_integral_weightSupportMinimizers
    (A : κ → ι → ℚ) (w : J → ι → ℚ) (S : Set (Finset J))
    (hne : ∃ s ∈ S, ∃ x : EuclideanSpace ℝ ι, ∀ j ∈ s, 0 < rationalWeight (w j) x) :
    let x (z : ι → ℤ) := realWeightCoordinates fun i => (z i : ℚ)
    let len (z : ι → ℤ) := ‖weightMetricVector A (x z)‖
    let bound (d : ℕ) (s : Finset J) (z : ι → ℤ) := ∀ j ∈ s, (d : ℝ) ≤ rationalWeight (w j) (x z)
    ∃ d : ℕ, 0 < d ∧ ∃ ℓ : ℝ,
      (∃ s ∈ S, ∃ z, bound d s z ∧ len z = ℓ) ∧
      ∀ s ∈ S, ∀ z z', bound d s z → bound d s z' → len z = ℓ → len z' = ℓ → z = z' := by
  obtain ⟨s, hs, q, hq, hmin, -⟩ := exists_rat_leastNorm_weightSupports A w S hne
  obtain ⟨d, hd, z, hz⟩ := exists_integral_multiple_weightCoordinates q
  let x (z : ι → ℤ) := realWeightCoordinates fun i => (z i : ℚ)
  let len (z : ι → ℤ) := ‖weightMetricVector A (x z)‖
  let bound (s : Finset J) (z : ι → ℤ) := ∀ j ∈ s, (d : ℝ) ≤ rationalWeight (w j) (x z)
  have hdR : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hzBound : bound s z := by
    intro j hj
    have h := hq (⟨j, hj⟩ : {j // j ∈ s})
    change 1 ≤ rationalWeight (w j) (realWeightCoordinates q) at h
    change (d : ℝ) ≤ rationalWeight (w j) (x z)
    rw [show x z = (d : ℝ) • realWeightCoordinates q from hz, map_smul, smul_eq_mul]
    exact le_mul_of_one_le_right hdR.le h
  refine ⟨d, hd, len z, ⟨s, hs, z, hzBound, rfl⟩, ?_⟩
  let normalize (z : ι → ℤ) := (d : ℝ)⁻¹ • x z
  have hnormalize {s' : Finset J} {z' : ι → ℤ} (h : bound s' z') :
      normalize z' ∈ weightSupportRegion w s' := by
    intro j
    change 1 ≤ rationalWeight (w j.val) ((d : ℝ)⁻¹ • x z')
    rw [map_smul, smul_eq_mul, ← inv_mul_cancel₀ hdR.ne']
    exact mul_le_mul_of_nonneg_left (h j.val j.property) (inv_nonneg.mpr hdR.le)
  have hnormalizeNorm {z' : ι → ℤ} (h : len z' = len z) :
      ‖weightMetricVector A (normalize z')‖ = ‖weightMetricVector A (realWeightCoordinates q)‖ := by
    have hscale (y : EuclideanSpace ℝ ι) (a : ℝ) (ha : 0 ≤ a) :
        ‖weightMetricVector A (a • y)‖ = a * ‖weightMetricVector A y‖ := by
      rw [weightMetricVector_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
    change ‖weightMetricVector A ((d : ℝ)⁻¹ • x z')‖ = _
    rw [hscale _ _ (inv_nonneg.mpr hdR.le)]
    change (d : ℝ)⁻¹ * len z' = _
    rw [h]
    change (d : ℝ)⁻¹ * ‖weightMetricVector A (x z)‖ = _
    rw [show x z = (d : ℝ) • realWeightCoordinates q from hz, hscale _ _ hdR.le,
      ← mul_assoc, inv_mul_cancel₀ hdR.ne', one_mul]
  intro s' hs' z₁ z₂ h₁ h₂ hl₁ hl₂
  have hx₁ := hnormalize h₁
  have hx₂ := hnormalize h₂
  obtain ⟨q', hq', hqmin⟩ := exists_rat_leastNorm_weightSupport A w s' ⟨_, hx₁⟩
  have hnorm (y : ι → ℤ) (hy : normalize y ∈ weightSupportRegion w s') (hl : len y = len z) :
      normalize y = realWeightCoordinates q' :=
    (hqmin _ hy).2 (le_antisymm (hqmin _ hy).1
      ((hnormalizeNorm hl).le.trans (hmin _ hs' _ hq')))
  have heq := (hnorm z₁ hx₁ hl₁).trans (hnorm z₂ hx₂ hl₂).symm
  funext i
  have hi := congrArg (fun y : EuclideanSpace ℝ ι => y i) heq
  simp only [normalize, PiLp.smul_apply, smul_eq_mul, x, realWeightCoordinates_apply,
    Rat.cast_intCast] at hi
  exact_mod_cast mul_left_cancel₀ (inv_ne_zero hdR.ne') hi

end Langlands.Analysis

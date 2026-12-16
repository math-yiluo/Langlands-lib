import Langlands.Global.GeneralLinearResidualDatumStripSubdivision

/-! # Admissible real centres for successive singleton shifts -/
noncomputable section
open Set
set_option autoImplicit false
namespace Langlands.Global.GeneralLinearResidual.HeightIntervalChart

variable {b : ℕ} (D : HeightIntervalChart b)

/-- The first `t` intervals lie far to the right of all those following them,
while the remaining centres lie in a cluster of diameter less than `η`. -/
def IsAdmissibleCentre (x : D.Centre) (t : ℕ) (R η : ℝ) : Prop :=
  (∀ i h : Fin D.k, i < h → i.val < t → R < x.val i - x.val h) ∧
    (∀ i h : Fin D.k, t ≤ i.val → t ≤ h.val → |x.val i - x.val h| < η)

theorem centreWeight_pos : 0 < ∑ i, ((D.m i * D.d i : ℕ) : ℝ) := by
  apply Finset.sum_pos _ ⟨⟨0, D.hk⟩, Finset.mem_univ _⟩
  intro i _
  exact_mod_cast Nat.mul_pos (D.hm i) (D.hd i)

/-- Project arbitrary heights to the rank-weighted hyperplane along the diagonal. -/
def centreOfHeights (z : Fin D.k → ℝ) : D.Centre :=
  ⟨fun i => z i - (∑ a, ((D.m a * D.d a : ℕ) : ℝ) * z a) /
      ∑ a, ((D.m a * D.d a : ℕ) : ℝ), by
    rw [LinearMap.mem_ker, intervalCentreForm_apply]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [mul_div_assoc', mul_comm (∑ i, ((D.m i * D.d i : ℕ) : ℝ)),
      mul_div_cancel_right₀ _ D.centreWeight_pos.ne', sub_self]⟩

theorem centreOfHeights_sub (z : Fin D.k → ℝ) (i h : Fin D.k) :
    (D.centreOfHeights z).val i - (D.centreOfHeights z).val h = z i - z h := by
  exact sub_sub_sub_cancel_right _ _ _

/-- A small injective perturbation separates arbitrary integral levels modulo half. -/
theorem separatedModHalf_centreOfHeights (a : Fin D.k → ℕ) (z : Fin D.k → ℝ)
    (hz : Function.Injective z) (hsmall : ∀ i h, |z i - z h| < 1 / 2) :
    D.SeparatedModHalf (D.centreOfHeights (fun i => (a i : ℝ) - z i)) univ := by
  have hsep : D.SeparatedModHalf (D.centreOfHeights z) univ := by
    refine separatedModHalf_of_close ?_ (fun i _ h _ => ?_)
    · intro i _ h _ he
      apply hz
      rw [← sub_eq_zero, ← D.centreOfHeights_sub, he, sub_self]
    · rw [D.centreOfHeights_sub]
      exact hsmall i h
  intro i hi h hh n hn
  rw [D.centreOfHeights_sub] at hn
  apply hsep i hi h hh (2 * ((a i : ℤ) - a h) - n)
  rw [D.centreOfHeights_sub]
  push_cast
  linarith

/-- Normalize a step whose effect on differences is to raise `j` by `H`. -/
theorem exists_unit_centreStep (x y : D.Centre) (j : Fin D.k) (hj : ∃ h, h ≠ j)
    (H : ℝ) (hH : 0 < H)
    (hdiff : ∀ h, h ≠ j → y.val j - y.val h = x.val j - x.val h + H) :
    ∃ (u : IntervalCentreEuclideanSpace D.m D.d) (c r : ℝ), ‖u‖ = 1 ∧ 0 < c ∧ 0 < r ∧
      y = x + r • (intervalCentreEuclideanEquiv D.m D.d D.hm).symm u ∧
      (∀ h, h ≠ j → intervalCentreDifference D.hm j h u = c) ∧ r * c = H := by
  let e := intervalCentreEuclideanEquiv D.m D.d D.hm
  let v := e (y - x)
  have hv (h : Fin D.k) (hh : h ≠ j) : intervalCentreDifference D.hm j h v = H := by
    rw [intervalCentreDifference_apply, show e.symm v = y - x from e.symm_apply_apply _]
    change y.val j - x.val j - (y.val h - x.val h) = H
    linarith [hdiff h hh]
  have hpos : 0 < ‖v‖ := by
    obtain ⟨h, hh⟩ := hj
    apply norm_pos_iff.mpr
    intro hzero
    have hbad := hv h hh
    rw [hzero, map_zero] at hbad
    exact hH.ne hbad
  refine ⟨‖v‖⁻¹ • v, ‖v‖⁻¹ * H, ‖v‖, ?_, by positivity, hpos, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hpos).le, inv_mul_cancel₀ hpos.ne']
  · rw [← map_smul, smul_inv_smul₀ hpos.ne', show e.symm v = y - x from e.symm_apply_apply _,
      add_sub_cancel]
  · intro h hh
    rw [map_smul, hv h hh, smul_eq_mul]
  · rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]

private def level (N t : ℕ) (i : Fin D.k) : ℕ :=
  if i.val < t then (D.k - i.val) * N else 0

private theorem level_gap (N t : ℕ) (i h : Fin D.k) (hih : i < h) (hi : i.val < t) :
    D.level N t h + N ≤ D.level N t i := by
  unfold level
  rw [ite_eq_left hi]
  split
  · rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  · rw [zero_add]
    exact Nat.le_mul_of_pos_left _ (by omega)

private theorem level_step (N : ℕ) (j h : Fin D.k) (hh : h ≠ j) :
    D.level N (j.val + 1) h = D.level N j.val h := by
  simp only [level, show h.val < j.val + 1 ↔ h.val < j.val by omega]

private theorem exists_offset (η : ℝ) (hη : 0 < η) :
    ∃ z : Fin D.k → ℝ, StrictMono z ∧ ∀ i h, |z i - z h| < min η (1 / 2) := by
  let δ := min η (1 / 2)
  let ε := δ / (D.k : ℝ)
  have hk : (0 : ℝ) < D.k := by exact_mod_cast D.hk
  have hε : 0 < ε := div_pos (lt_min hη (by norm_num)) hk
  have hbound (i : Fin D.k) : ε * (i.val : ℝ) < δ := by
    calc
      _ < ε * D.k := mul_lt_mul_of_pos_left (by exact_mod_cast i.isLt) hε
      _ = _ := div_mul_cancel₀ _ hk.ne'
  refine ⟨fun i => ε * i.val, fun i h hih => ?_, fun i h => ?_⟩
  · exact mul_lt_mul_of_pos_left (by exact_mod_cast (show i.val < h.val from hih)) hε
  · have hnonneg (i : Fin D.k) : 0 ≤ ε * i.val := by positivity
    change |ε * i.val - ε * h.val| < δ
    rw [abs_lt]
    constructor <;> linarith [hbound i, hbound h, hnonneg i, hnonneg h]

/-- A simultaneous choice of separated real bases. The segment from `X j` to
`X (j+1)` raises just interval `j` relative to the others. All prospective
singleton crossings with later intervals occur in its interior, at distinct times. -/
theorem exists_orderedAdmissibleCentres (R η : ℝ) (hη : 0 < η) :
    ∃ X : ℕ → D.Centre,
      (∀ t, StrictAnti (X t).val) ∧
      (∀ t, D.IsAdmissibleCentre (X t) t R η ∧ D.SeparatedModHalf (X t) univ) ∧
      ∀ j : Fin D.k, (∃ h, h ≠ j) →
        ∃ (u : IntervalCentreEuclideanSpace D.m D.d) (c r : ℝ), ‖u‖ = 1 ∧ 0 < c ∧ 0 < r ∧
          X (j.val + 1) = X j.val + r • (intervalCentreEuclideanEquiv D.m D.d D.hm).symm u ∧
          (∀ h, h ≠ j → intervalCentreDifference D.hm j h u = c) ∧
          (∀ h, j < h → D.crossingTime (X j.val) j c h ∈ Ioo 0 r) ∧
          Function.Injective (D.crossingTime (X j.val) j c) := by
  obtain ⟨z, hz, hzsmall⟩ := D.exists_offset η hη
  obtain ⟨M, hM⟩ := (Set.finite_range D.m).bddAbove
  obtain ⟨N, hN⟩ := exists_nat_gt (max R ((M : ℝ) + 1))
  have hRN := (max_lt_iff.mp hN).1
  have hMN := (max_lt_iff.mp hN).2
  have hNpos : 0 < (N : ℝ) := lt_trans (by positivity) hMN
  let X := fun t => D.centreOfHeights (fun i => (D.level N t i : ℝ) - z i)
  have hsep (t : ℕ) : D.SeparatedModHalf (X t) univ :=
    D.separatedModHalf_centreOfHeights _ z hz.injective (fun i h => (lt_min_iff.mp (hzsmall i h)).2)
  refine ⟨X, ?_, fun t => ⟨⟨?_, ?_⟩, hsep t⟩, ?_⟩
  · intro t i h hih
    have hle : D.level N t h ≤ D.level N t i := by
      by_cases hi : i.val < t
      · exact le_trans (Nat.le_add_right _ _) (D.level_gap N t i h hih hi)
      · simp [level, show ¬h.val < t by omega]
    apply sub_pos.mp
    dsimp only [X]
    rw [D.centreOfHeights_sub]
    have hl : (D.level N t h : ℝ) ≤ D.level N t i := by exact_mod_cast hle
    linarith [hz hih]
  · intro i h hih hi
    dsimp only [X]
    rw [D.centreOfHeights_sub]
    have hgap : (D.level N t h : ℝ) + N ≤ D.level N t i := by
      exact_mod_cast D.level_gap N t i h hih hi
    linarith [hz hih]
  · intro i h hi hh
    dsimp only [X]
    rw [D.centreOfHeights_sub]
    simp only [level, ite_eq_right (not_lt.mpr hi), ite_eq_right (not_lt.mpr hh),
      Nat.cast_zero, zero_sub, neg_sub_neg, abs_sub_comm (z h)]
    exact (lt_min_iff.mp (hzsmall i h)).1
  intro j hj
  let H := ((D.k - j.val : ℕ) : ℝ) * N
  have hNH : (N : ℝ) ≤ H := by
    have h : (1 : ℝ) ≤ ((D.k - j.val : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ D.k - j.val by omega)
    exact le_mul_of_one_le_left hNpos.le h
  have hdiff (h : Fin D.k) (hh : h ≠ j) :
      (X (j.val + 1)).val j - (X (j.val + 1)).val h =
        (X j.val).val j - (X j.val).val h + H := by
    dsimp only [X]
    rw [D.centreOfHeights_sub, D.centreOfHeights_sub, D.level_step N j h hh]
    simp only [level, lt_add_one, ite_true, lt_self_iff_false, ite_false, Nat.cast_zero,
      Nat.cast_mul, H]
    ring
  obtain ⟨u, c, r, hu, hc, hr, he, hdir, hrc⟩ :=
    D.exists_unit_centreStep _ _ j hj H (hNpos.trans_le hNH) hdiff
  refine ⟨u, c, r, hu, hc, hr, he, hdir, ?_, injOn_univ.mp ((hsep j.val).injOn_crossingTime j hc.ne')⟩
  intro h hjh
  have hg : (X j.val).val j - (X j.val).val h = z h - z j := by
    dsimp only [X]
    rw [D.centreOfHeights_sub]
    simp [level, not_lt.mpr (show j.val ≤ h.val from hjh.le), sub_eq_add_neg, add_comm]
  have hmh : (D.m h : ℝ) ≤ M := by exact_mod_cast hM (Set.mem_range_self h)
  have hzlt := (abs_lt.mp (lt_min_iff.mp (hzsmall h j)).2).2
  rw [crossingTime, singletonLinePole_re, hg, mem_Ioo, div_lt_iff₀ hc]
  exact ⟨div_pos (by linarith [Nat.cast_nonneg (α := ℝ) (D.m h)]) hc, by linarith [hz hjh]⟩

/-- The separated bases and segments without the ordering condition. -/
theorem exists_admissibleCentres (R η : ℝ) (hη : 0 < η) :
    ∃ X : ℕ → D.Centre,
      (∀ t, D.IsAdmissibleCentre (X t) t R η ∧ D.SeparatedModHalf (X t) univ) ∧
      ∀ j : Fin D.k, (∃ h, h ≠ j) →
        ∃ (u : IntervalCentreEuclideanSpace D.m D.d) (c r : ℝ), ‖u‖ = 1 ∧ 0 < c ∧ 0 < r ∧
          X (j.val + 1) = X j.val + r • (intervalCentreEuclideanEquiv D.m D.d D.hm).symm u ∧
          (∀ h, h ≠ j → intervalCentreDifference D.hm j h u = c) ∧
          (∀ h, j < h → D.crossingTime (X j.val) j c h ∈ Ioo 0 r) ∧
          Function.Injective (D.crossingTime (X j.val) j c) := by
  obtain ⟨X, _, hX⟩ := D.exists_orderedAdmissibleCentres R η hη
  exact ⟨X, hX⟩

end Langlands.Global.GeneralLinearResidual.HeightIntervalChart

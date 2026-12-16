import Langlands.MathlibBase

/-! # Approximating shifted profiles by finite sums of separated profiles

A smooth compactly supported function `h₀` on `ℝ^m` is uniformly approximated, on all shifts
`c` of norm at most `C`, by finite sums `x ↦ ∑ χ_y(x) h₀(y + c)` of products of smooth compactly
supported functions of `x` with shifts of `h₀` by fixed points `y`. The error is supported in a
fixed compact set. -/

noncomputable section

open Metric Set
open scoped Pointwise

namespace Langlands.Analysis

/-- **Separated approximation of shifted profiles.** For a smooth compactly supported
`h₀ : ℝ^m → ℂ`, a bound `C` and `ε > 0`, there are finitely many points `y` and smooth compactly
supported real functions `χ_y` with
`‖h₀(x + c) - ∑_y χ_y(x) h₀(y + c)‖ ≤ ε · 1_{K₀}(x)` for all `x` and all `‖c‖ ≤ C`, where
`K₀ = tsupport h₀ + closedBall 0 (C + 1)`. -/
def ProfilePartitionApproximationStatement : Prop :=
  ∀ (m : ℕ) (h₀ : (Fin m → ℝ) → ℂ), ContDiff ℝ (⊤ : ℕ∞) h₀ → HasCompactSupport h₀ →
    ∀ (C ε : ℝ), 0 ≤ C → 0 < ε →
    ∃ (s : Finset (Fin m → ℝ)) (χ : (Fin m → ℝ) → (Fin m → ℝ) → ℝ),
      (∀ y ∈ s, ContDiff ℝ (⊤ : ℕ∞) (χ y)) ∧ (∀ y ∈ s, HasCompactSupport (χ y)) ∧
      ∀ x c : Fin m → ℝ, ‖c‖ ≤ C →
        ‖h₀ (x + c) - ∑ y ∈ s, (χ y x : ℂ) * h₀ (y + c)‖ ≤
          ε * (tsupport h₀ + closedBall (0 : Fin m → ℝ) (C + 1)).indicator 1 x

theorem profilePartitionApproximation : ProfilePartitionApproximationStatement := by
  classical
  intro m h₀ hh₀ hc C ε hC hε
  obtain ⟨L, hL⟩ := hh₀.lipschitzWith_of_hasCompactSupport hc (by simp)
  set δ : ℝ := min 1 (ε / ((L : ℝ) + 1)) with hδ
  have hδpos : 0 < δ := lt_min one_pos (div_pos hε (by positivity))
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hLδ : (L : ℝ) * δ ≤ ε := by
    have h1 : δ ≤ ε / ((L : ℝ) + 1) := min_le_right _ _
    have h2 : (L : ℝ) * δ ≤ ((L : ℝ) + 1) * δ :=
      mul_le_mul_of_nonneg_right (by linarith) hδpos.le
    calc (L : ℝ) * δ ≤ ((L : ℝ) + 1) * δ := h2
      _ ≤ ((L : ℝ) + 1) * (ε / ((L : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ε := by field_simp
  set E₁ : Set (Fin m → ℝ) := tsupport h₀ + closedBall 0 C with hE₁
  have hE₁c : IsCompact E₁ := hc.isCompact.add (isCompact_closedBall 0 C)
  obtain ⟨t, htE, hcover⟩ := hE₁c.elim_nhds_subcover (fun y => ball y δ)
    (fun y _ => ball_mem_nhds y hδpos)
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := modelWithCornersSelf ℝ
    (Fin m → ℝ)) hE₁c.isClosed (fun i : t => ball i.val δ) (fun _ => isOpen_ball) (by
      intro x hx
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hcover hx)
      exact mem_iUnion.mpr ⟨⟨y, hy⟩, hxy⟩)
  let χ : (Fin m → ℝ) → (Fin m → ℝ) → ℝ := fun y x => if h : y ∈ t then f ⟨y, h⟩ x else 0
  have hχ (y : Fin m → ℝ) (hy : y ∈ t) (x : Fin m → ℝ) : χ y x = f ⟨y, hy⟩ x := by
    simp [χ, hy]
  have hsum (x : Fin m → ℝ) : ∑ y ∈ t, χ y x = ∑ i : t, f i x := by
    rw [← Finset.sum_attach]
    exact Finset.sum_congr rfl fun i _ => hχ i.val i.property x
  have hsum_le (x : Fin m → ℝ) : ∑ y ∈ t, χ y x ≤ 1 := by
    rw [hsum, ← finsum_eq_sum_of_fintype]
    exact f.sum_le_one x
  have hsupp (y : Fin m → ℝ) (hy : y ∈ t) (x : Fin m → ℝ) (hx : χ y x ≠ 0) : dist x y < δ := by
    rw [hχ y hy] at hx
    exact mem_ball.mp (hf ⟨y, hy⟩ (subset_tsupport _ hx))
  refine ⟨t, χ, fun y hy => ?_, fun y hy => ?_, fun x c hcC => ?_⟩
  · have h := (f ⟨y, hy⟩).contMDiff
    have h' : ContDiff ℝ (⊤ : ℕ∞) (f ⟨y, hy⟩ : (Fin m → ℝ) → ℝ) :=
      contMDiff_iff_contDiff.mp h
    convert h' using 1
    funext x
    exact hχ y hy x
  · refine (isCompact_closedBall y δ).of_isClosed_subset (isClosed_tsupport _) ?_
    refine closure_minimal ?_ isClosed_closedBall
    intro x hx
    have hx' : f ⟨y, hy⟩ x ≠ 0 := by
      have h0 : χ y x ≠ 0 := hx
      rwa [hχ y hy] at h0
    exact (mem_ball.mp (hf ⟨y, hy⟩ (subset_tsupport _ hx'))).le
  · -- the uncovered part vanishes
    have hrest : ((1 - ∑ y ∈ t, χ y x : ℝ) : ℂ) * h₀ (x + c) = 0 := by
      by_cases hx : x ∈ E₁
      · have h1 : ∑ y ∈ t, χ y x = 1 := by
          rw [hsum, ← finsum_eq_sum_of_fintype]
          exact f.sum_eq_one hx
        rw [h1, sub_self, Complex.ofReal_zero, zero_mul]
      · have h0 : h₀ (x + c) = 0 := by
          by_contra hne
          apply hx
          refine ⟨x + c, subset_tsupport _ hne, -c, ?_, ?_⟩
          swap
          · show x + c + -c = x
            abel
          simpa [mem_closedBall, dist_zero_right, norm_neg] using hcC
        rw [h0, mul_zero]
    have herr : h₀ (x + c) - ∑ y ∈ t, (χ y x : ℂ) * h₀ (y + c) =
        ∑ y ∈ t, (χ y x : ℂ) * (h₀ (x + c) - h₀ (y + c)) := by
      have h := hrest
      rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_sum, sub_mul, one_mul,
        Finset.sum_mul] at h
      rw [Finset.sum_congr rfl fun y _ => mul_sub _ _ _, Finset.sum_sub_distrib]
      linear_combination h
    have hbound : ‖h₀ (x + c) - ∑ y ∈ t, (χ y x : ℂ) * h₀ (y + c)‖ ≤ (L : ℝ) * δ := by
      rw [herr]
      calc ‖∑ y ∈ t, (χ y x : ℂ) * (h₀ (x + c) - h₀ (y + c))‖
          ≤ ∑ y ∈ t, ‖(χ y x : ℂ) * (h₀ (x + c) - h₀ (y + c))‖ := norm_sum_le _ _
        _ ≤ ∑ y ∈ t, χ y x * ((L : ℝ) * δ) := by
          refine Finset.sum_le_sum fun y hy => ?_
          have hχ0 : 0 ≤ χ y x := by rw [hχ y hy]; exact f.nonneg _ x
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hχ0]
          by_cases hz : χ y x = 0
          · rw [hz, zero_mul, zero_mul]
          refine mul_le_mul_of_nonneg_left ?_ hχ0
          have hd := hsupp y hy x hz
          have hl := hL.dist_le_mul (x + c) (y + c)
          rw [dist_eq_norm, dist_eq_norm] at hl
          rw [add_sub_add_right_eq_sub] at hl
          rw [dist_eq_norm] at hd
          calc ‖h₀ (x + c) - h₀ (y + c)‖ ≤ (L : ℝ) * ‖x - y‖ := hl
            _ ≤ (L : ℝ) * δ := mul_le_mul_of_nonneg_left hd.le L.coe_nonneg
        _ = (∑ y ∈ t, χ y x) * ((L : ℝ) * δ) := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * ((L : ℝ) * δ) :=
          mul_le_mul_of_nonneg_right (hsum_le x) (by positivity)
        _ = (L : ℝ) * δ := one_mul _
    by_cases hK : x ∈ tsupport h₀ + closedBall (0 : Fin m → ℝ) (C + 1)
    · rw [indicator_of_mem hK, Pi.one_apply, mul_one]
      exact hbound.trans hLδ
    · rw [indicator_of_notMem hK, mul_zero]
      have hzero : ∀ y ∈ t, χ y x = 0 := by
        intro y hy
        by_contra hz
        apply hK
        obtain ⟨a, ha, b, hb, hab⟩ := htE y hy
        refine ⟨a, ha, b + (x - y), ?_, ?_⟩
        · rw [mem_closedBall, dist_zero_right]
          have hb' : ‖b‖ ≤ C := by simpa [mem_closedBall, dist_zero_right] using hb
          have hxy : ‖x - y‖ < δ := by simpa [dist_eq_norm] using hsupp y hy x hz
          calc ‖b + (x - y)‖ ≤ ‖b‖ + ‖x - y‖ := norm_add_le _ _
            _ ≤ C + 1 := add_le_add hb' (hxy.le.trans hδ1)
        · have hab' : a + b = y := hab
          show a + (b + (x - y)) = x
          rw [← add_assoc, hab']
          abel
      rw [herr, Finset.sum_eq_zero fun y hy => by rw [hzero y hy, Complex.ofReal_zero, zero_mul],
        norm_zero]

end Langlands.Analysis

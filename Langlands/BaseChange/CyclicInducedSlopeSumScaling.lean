import Langlands.BaseChange.CyclicInducedSlopeTableScaling
import Langlands.BaseChange.CyclicJacquetOrderSliceScaling

/-! # Scaling the finite sum for the induced prescribed-slope trace -/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear Geometric RotationCosetTables CyclicJacquetTableRefinement
  MinimalRepresentativeTables

set_option allowUnsafeReducibility true in
attribute [local reducible] scaleShape

/-- The compact order-slice sum at a rank given with its positivity proof. -/
def cyclicOrderSliceSumAtRank {N : ℕ} (C : BlockShape N) (hN : 0 < N)
    (q n r : ℕ) (k : ℤ) : ℂ := by
  cases N with
  | zero => omega
  | succ m => exact cyclicOrderSliceSum C q n r k

/-- The residue power associated with the rank difference and determinant order. -/
def cyclicInducedSlopeScalingFactor (N n q k : ℕ) : ℂ :=
  (((q : ℝ) ^ (((N : ℝ) - n) / 2 * (k : ℝ)) : ℝ) : ℂ)

private theorem orderSliceSumAtRank_scale {n N r : ℕ} (h : r * n = N) (hr : 0 < r)
    (hn : 0 < n) (hN : 0 < N) (C : BlockShape n) (q k : ℕ) (hq : 0 < (q : ℝ)) :
    cyclicOrderSliceSumAtRank (scaleShape C r N h hr) hN q n r ((r * k : ℕ) : ℤ) =
      cyclicInducedSlopeScalingFactor N n q (r * k) *
        cyclicOrderSliceSumAtRank C hn (q ^ r) n 1 (k : ℤ) := by
  cases n with
  | zero => omega
  | succ a =>
    cases N with
    | zero => omega
    | succ b => exact cyclicOrderSliceScaling h hr C q k hq

private theorem orderSliceSumAtRank_eq_zero {N : ℕ} (C : BlockShape N) (hN : 0 < N)
    (q n r : ℕ) (k : ℤ) (hC : ¬ ∀ j, r ∣ C.size j) :
    cyclicOrderSliceSumAtRank C hN q n r k = 0 := by
  cases N with
  | zero => omega
  | succ m => exact cyclicOrderSliceSum_eq_zero_of_not_dvd C q n r k hC

open Classical in
/-- Sum of the weighted products of the block compact traces. -/
def cyclicInducedSlopeSliceSum {m : ℕ} (B C : BlockShape (m + 1))
    (q r : ℕ) (d : Fin B.length → ℕ) : ℂ :=
  parahoricOrderSliceOrderWeight B q (fun i => (d i : ℤ)) *
    ∑ w : MinimalRepresentatives B C, ∏ i,
      cyclicOrderSliceSumAtRank (parahoricOrderSliceBlockShape B C w i) (B.positive i)
        q (B.size i / r) r (d i : ℤ)

private theorem inducedSlopeWeights_scale {m n r : ℕ} (h : r * (n + 1) = m + 1) (hr : 0 < r)
    (B : BlockShape (n + 1)) (q : ℕ) (hq : 0 < (q : ℝ)) (d : Fin B.length → ℕ) :
    let B' := scaleShape B r (m + 1) h hr
    parahoricOrderSliceOrderWeight B' q (fun i => ((r * d i : ℕ) : ℤ)) *
        (∏ i, cyclicInducedSlopeScalingFactor (B'.size i) (B.size i) q (r * d i)) =
      cyclicInducedSlopeScalingFactor (m + 1) (n + 1) q (r * ∑ i, d i) *
        parahoricOrderSliceOrderWeight B (q ^ r) (fun i => (d i : ℤ)) := by
  dsimp only
  simp only [parahoricOrderSliceOrderWeight, cyclicInducedSlopeScalingFactor,
    Real.sqrt_eq_rpow, ← Real.rpow_intCast, Nat.cast_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul hq.le, ← Complex.ofReal_mul, ← Complex.ofReal_prod, ← Real.rpow_add hq,
    ← Real.rpow_sum_of_pos hq]
  congr 2
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Nat.cast_mul,
    Nat.cast_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Scale the margins and determinant orders, and replace the lower residue
cardinality by `q ^ r`. The scaled table sum acquires the common rank factor. -/
def CyclicInducedSlopeSumScalingStatement : Prop :=
  ∀ {m n r : ℕ} (h : r * (n + 1) = m + 1) (hr : 0 < r)
    (B C : BlockShape (n + 1)) (q : ℕ) (_hq : 0 < (q : ℝ)) (d : Fin B.length → ℕ),
    cyclicInducedSlopeSliceSum (scaleShape B r (m + 1) h hr) (scaleShape C r (m + 1) h hr)
        q r (fun i => r * d i) =
      cyclicInducedSlopeScalingFactor (m + 1) (n + 1) q (r * ∑ i, d i) *
        cyclicInducedSlopeSliceSum B C (q ^ r) 1 d

open Classical in
theorem cyclicInducedSlopeSumScaling : CyclicInducedSlopeSumScalingStatement := by
  intro m n r h hr B C q hq d
  let B' := scaleShape B r (m + 1) h hr
  let C' := scaleShape C r (m + 1) h hr
  let good (w : MinimalRepresentatives B' C') :=
    ∀ i j, r ∣ (parahoricOrderSliceBlockShape B' C' w i).size j
  let upper (w : MinimalRepresentatives B' C') (i : Fin B.length) :=
    cyclicOrderSliceSumAtRank (parahoricOrderSliceBlockShape B' C' w i) (B'.positive i)
      q (B'.size i / r) r ((r * d i : ℕ) : ℤ)
  let lower (w : MinimalRepresentatives B C) (i : Fin B.length) :=
    cyclicOrderSliceSumAtRank (parahoricOrderSliceBlockShape B C w i) (B.positive i)
      (q ^ r) (B.size i / 1) 1 (d i : ℤ)
  let weight (i : Fin B.length) :=
    cyclicInducedSlopeScalingFactor (B'.size i) (B.size i) q (r * d i)
  have hzero (w : MinimalRepresentatives B' C') (hw : ¬ good w) : (∏ i, upper w i) = 0 := by
    obtain ⟨i, hi⟩ := not_forall.mp hw
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact orderSliceSumAtRank_eq_zero _ _ _ _ _ _ hi
  let correspond := orderSliceRepresentativesScale h hr B C
  have hterm (w : MinimalRepresentatives B C) (i : Fin B.length) :
      upper (correspond w).val i = weight i * lower w i := by
    have hshape := cyclicInducedSlopeTableScaling h hr B C w i
    dsimp only [upper, lower, weight]
    rw [hshape, show B'.size i / r = B.size i from Nat.mul_div_cancel_left _ hr, Nat.div_one]
    exact orderSliceSumAtRank_scale rfl hr (B.positive i) (B'.positive i) _ q (d i) hq
  have hsum : (∑ w, ∏ i, upper w i) =
      ∑ w : {w : MinimalRepresentatives B' C' // good w}, ∏ i, upper w.val i := by
    rw [← Finset.sum_subtype (Finset.univ.filter good) (by simp) (fun w => ∏ i, upper w i)]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun w hw hn => ?_
    exact hzero w fun hg => hn (Finset.mem_filter.mpr ⟨hw, hg⟩)
  change parahoricOrderSliceOrderWeight B' q (fun i => ((r * d i : ℕ) : ℤ)) *
      (∑ w, ∏ i, upper w i) = _
  rw [hsum, ← correspond.sum_comp (fun w => ∏ i, upper w.val i)]
  simp_rw [hterm, Finset.prod_mul_distrib]
  rw [← Finset.mul_sum, ← mul_assoc, inducedSlopeWeights_scale h hr B q hq d, mul_assoc]
  rfl

end Langlands.BaseChange

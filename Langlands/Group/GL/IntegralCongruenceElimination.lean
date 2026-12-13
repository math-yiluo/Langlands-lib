import Langlands.Group.GL.IntegralOppositeBruhat

/-! # Triangular factorization in the first principal congruence subgroup -/

noncomputable section

namespace Langlands.GeneralLinear.IntegralReduction

open TorusConjugateIntegral Conductor IsLocalRing

variable {F : Type*} [Field F] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
  {v : Valuation F Γ₀} {m : ℕ}
local notation "K" => integralSubgroup (Valuation.integer v) m

theorem reduction_entry_zero (a : K) (i j : Fin (m+1)) :
    reduction v.integer m a i j = 0 ↔ v (a.val i j) < 1 := by
  have he (x : v.integer) : x ∈ maximalIdeal v.integer ↔ v (x : F) < 1 := v.mem_maximalIdeal_iff
  rw [reduction_apply, residue_eq_zero_iff, he, integralEquiv_symm_apply_val]

theorem val_pivot {a : K} (ha : reduction v.integer m a = 1) (j : Fin (m+1)) :
    v (a.val j j) = 1 := by
  have h := (Valuation.mem_integer_iff v _).mp (((mem_integralSubgroup _ _ _).mp a.property).1 j j)
  exact h.eq_of_not_lt (by rw [← reduction_entry_zero, ha]; simp)

/-- The integral upper unipotent row operation clearing the column `j` above the pivot. -/
def clearAbove (a : K) (ha : reduction v.integer m a = 1) (j : Fin (m+1)) : K :=
  ⟨colOpGL j (colClear a.val.val j) (colClear_self _ _), by
    apply mem_integralSubgroup_of_upperUnipotent v
    · exact colOpGL_mem_upperUnipotent j _ _ fun i h => by simp [colClear, not_lt.mpr h.le]
    · apply colOp_mem_integer
      intro i
      unfold colClear
      split
      · rw [Valuation.mem_integer_iff, Valuation.map_neg, map_div₀, val_pivot ha, div_one]
        exact ((mem_integralSubgroup _ _ _).mp a.property).1 i j
      · exact zero_mem _⟩

lemma clearAbove_upper (a : K) (ha : reduction v.integer m a = 1) (j : Fin (m+1)) :
    (clearAbove a ha j).val ∈ upperUnipotent (m+1) F :=
  colOpGL_mem_upperUnipotent j (colClear a.val.val j) (colClear_self _ _) fun i h => by
    simp [colClear, not_lt.mpr h.le]

lemma reduction_clearAbove (a : K) (ha : reduction v.integer m a = 1) (j : Fin (m+1)) :
    reduction v.integer m (clearAbove a ha j) = 1 := by
  apply Matrix.GeneralLinearGroup.ext
  intro i l
  by_cases hil : i = l
  · subst l
    rw [reduction_apply]
    have he : (integralEquiv v.integer m).symm (clearAbove a ha j) i i = 1 := by
      apply Subtype.ext
      rw [integralEquiv_symm_apply_val]
      change colOp j (colClear a.val.val j) i i = 1
      rw [colOp_apply, ite_eq_left rfl]
      by_cases hij : i = j <;> simp [hij, colClear_self]
    rw [he, map_one]
    simp
  · simp only [Matrix.GeneralLinearGroup.coe_one, Matrix.one_apply, ite_eq_right hil]
    rw [reduction_entry_zero]
    change v (colOp j (colClear a.val.val j) i l) < 1
    rw [colOp_apply, ite_eq_right hil, zero_add]
    by_cases h : l = j
    · subst l
      rw [ite_eq_left rfl, colClear]
      split
      · rw [Valuation.map_neg, map_div₀, val_pivot ha, div_one, ← reduction_entry_zero, ha]
        simp [hil]
      · simp
    · simp [h]

lemma clearAbove_mul (a : K) (ha : reduction v.integer m a = 1) (j i l : Fin (m+1)) :
    (clearAbove a ha j * a).val i l = a.val i l + colClear a.val.val j i * a.val j l :=
  colOp_mul_apply _ _ _ _ _

private lemma exists_clearAbove (t : ℕ) (ht : t ≤ m+1) (a : K) (ha : reduction v.integer m a = 1)
    (hc : ∀ i j : Fin (m+1), i < j → t ≤ j.val → a.val i j = 0) :
    ∃ u : K, u.val ∈ upperUnipotent (m+1) F ∧ ∀ i j, i < j → (u * a).val i j = 0 := by
  induction t generalizing a with
  | zero => exact ⟨1, one_mem _, fun i j h => by rw [one_mul]; exact hc i j h (Nat.zero_le _)⟩
  | succ t ih =>
    let j : Fin (m+1) := ⟨t, by omega⟩
    let c := clearAbove a ha j
    have hb : reduction v.integer m (c * a) = 1 := by rw [map_mul, reduction_clearAbove, ha, one_mul]
    have hc' (i l : Fin (m+1)) (h : i < l) (hl : t ≤ l.val) : (c * a).val i l = 0 := by
      rw [show c = clearAbove a ha j from rfl, clearAbove_mul]
      rcases eq_or_lt_of_le (show j ≤ l from hl) with rfl | hj
      · have hn : a.val j j ≠ 0 := (Valuation.ne_zero_iff v).mp (by rw [val_pivot ha]; exact one_ne_zero)
        rw [colClear, ite_eq_left h, neg_mul, div_mul_cancel₀ _ hn, add_neg_cancel]
      · have htl : t+1 ≤ l.val := hj
        rw [hc _ _ h htl, hc _ _ hj htl, mul_zero, add_zero]
    obtain ⟨u, hu, he⟩ := ih (by omega) (c * a) hb hc'
    exact ⟨u * c, mul_mem hu (clearAbove_upper a ha j), by rwa [mul_assoc]⟩

theorem exists_upper_lower_of_reduction_one (a : K) (ha : reduction v.integer m a = 1) :
    ∃ u l : K, u.val ∈ upperUnipotent (m+1) F ∧ (∀ i j, i < j → l.val i j = 0) ∧ a = u * l := by
  obtain ⟨u, hu, he⟩ := exists_clearAbove (m+1) le_rfl a ha fun i j _ h => by omega
  exact ⟨u⁻¹, u * a, inv_mem hu, he, (inv_mul_cancel_left u a).symm⟩

end Langlands.GeneralLinear.IntegralReduction

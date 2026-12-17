import Langlands.Endoscopy.Real.RealEllipticActions

/-! # Pivot reduction in the paired spin model -/

noncomputable section

namespace Langlands.Endoscopy.Real.EllipticClifford

open EvenOrthogonal EllipticFiltration

variable {m : ℕ} {g : Spin m} {i j k : Index m}

/-- A nonzero entry isolated in both its row and its column. -/
structure Pivot (g : Spin m) (i j : Index m) : Prop where
  ne : vector m g i j ≠ 0
  column (k : Index m) : k ≠ i → vector m g k j = 0
  row (k : Index m) : k ≠ j → vector m g i k = 0

theorem inverse_entry (g : Spin m) (i j : Index m) :
    vector m g⁻¹ i j = vector m g j.swap i.swap := by
  rw [← pairedTranspose_vector]; rfl

theorem Pivot.inverse (h : Pivot g i j) : Pivot g⁻¹ j i := by
  have hc (k : Index m) : vector m g⁻¹ k i * vector m g i j = (1 : Mat m) k j := by
    rw [← map_one (vector m), ← inv_mul_cancel g, map_mul, Matrix.mul_apply,
      Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · intro a _ ha
      rw [h.column a ha, mul_zero]
  have hr (k : Index m) : vector m g i j * vector m g⁻¹ j k = (1 : Mat m) i k := by
    rw [← map_one (vector m), ← mul_inv_cancel g, map_mul, Matrix.mul_apply,
      Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · intro a _ ha
      rw [h.row a ha, zero_mul]
  constructor
  · intro hz
    simpa [hz] using hc j
  · intro k hk
    exact (mul_eq_zero.mp ((hc k).trans (Matrix.one_apply_ne hk))).resolve_right h.ne
  · intro k hk
    exact (mul_eq_zero.mp ((hr k).trans (Matrix.one_apply_ne hk.symm))).resolve_left h.ne

theorem Pivot.opposite (h : Pivot g i j) : Pivot g i.swap j.swap := by
  constructor
  · rw [← inverse_entry]; exact h.inverse.ne
  · intro k hk
    have e := h.inverse.row k.swap (by simpa using swapped hk)
    simpa [inverse_entry] using e
  · intro k hk
    have e := h.inverse.column k.swap (by simpa using swapped hk)
    simpa [inverse_entry] using e

theorem shear_mul_entry (g : Spin m) (h : k ≠ i) (z : ℂ) (a b : Index m) :
    vector m (shear h z * g) a b = vector m g a b +
      (if a = k then z * vector m g i b else 0) +
      (if a = i.swap then -z * vector m g k.swap b else 0) := by
  rw [map_mul, vector_shear]
  exact shear_entry k i a z (fun l => vector m g l b)

private theorem untouched (h : k ≠ i) (hi : vector m g i j ≠ 0) (hk : vector m g k j ≠ 0)
    {a b : Index m} (p : Pivot g a b) : a ≠ i ∧ a ≠ k := by
  have he : a ≠ i := by
    rintro rfl
    have hj : j = b := by by_contra he; exact hi (p.row j he)
    exact hk (hj.symm ▸ p.column k h)
  have he' : a ≠ k := by
    rintro rfl
    have hj : j = b := by by_contra he; exact hk (p.row j he)
    exact hi (hj.symm ▸ p.column i h.symm)
  exact ⟨he, he'⟩

theorem Pivot.shear_preserves {a b : Index m} (p : Pivot g a b)
    (h : k ≠ i) (hi : vector m g i j ≠ 0) (hk : vector m g k j ≠ 0) (z : ℂ) :
    Pivot (shear h z * g) a b := by
  obtain ⟨hai,hak⟩ := untouched h hi hk p
  obtain ⟨hai',hak'⟩ := untouched h hi hk p.opposite
  have has : a ≠ i.swap := fun e => hai' (by rw [e, Sum.swap_swap])
  have hks : k.swap ≠ a := fun e => hak' (by rw [← e, Sum.swap_swap])
  constructor
  · simpa [shear_mul_entry, hak, has] using p.ne
  · intro r hr
    simp [shear_mul_entry, p.column r hr, p.column i hai.symm, p.column k.swap hks]
  · intro r hr
    simp [shear_mul_entry, hak, has, p.row r hr]

theorem single_of_pair (hi : vector m g i j ≠ 0)
    (hz : ∀ k, k ≠ i → k ≠ i.swap → vector m g k j = 0) :
    ∀ k, k ≠ i → vector m g k j = 0 := by
  have e := isometry g j j
  rw [ite_eq_right (swap_ne j), Finset.sum_eq_add_of_mem i i.swap (Finset.mem_univ _)
    (Finset.mem_univ _) (swap_ne i).symm] at e
  · rw [Sum.swap_swap, mul_comm (vector m g i.swap j), ← two_mul] at e
    have he := (mul_eq_zero.mp e).resolve_left (by norm_num)
    intro k hk
    by_cases h : k = i.swap
    · subst k; exact (mul_eq_zero.mp he).resolve_left hi
    exact hz k hk h
  · rintro k _ ⟨h,h'⟩
    rw [hz k h h', zero_mul]

/-- A reduction to the pivot in row `i` of column `j`, preserving that row
and every previously isolated entry. -/
def ReducesColumn (g : Spin m) (i j : Index m) (u : Spin m) : Prop :=
  (∀ r, r ≠ i → vector m (u * g) r j = 0) ∧
  (∀ b, vector m (u * g) i b = vector m g i b) ∧
  ∀ a b, Pivot g a b → Pivot (u * g) a b

private theorem reduce_on {d : Index m → ℤ} (s : Finset (Index m))
    (pos : ∀ k ∈ s, d i < d k) (g : Spin m) (hi : vector m g i j ≠ 0)
    (supp : ∀ k, k ≠ i → k ≠ i.swap → vector m g k j ≠ 0 → k ∈ s) :
    ∃ u ∈ radical d, ReducesColumn g i j u := by
  induction s using Finset.strongInductionOn generalizing g with | _ s ih
  by_cases h : ∃ k, k ≠ i ∧ k ≠ i.swap ∧ vector m g k j ≠ 0
  · obtain ⟨k, hki, hks, hk⟩ := h
    have hm := supp k hki hks hk
    let z := -(vector m g k j) / vector m g i j
    let a := shear hki z
    have hr (b : Index m) : vector m (a * g) i b = vector m g i b := by
      simp [a, shear_mul_entry, hki.symm, (swap_ne i).symm]
    have hz : vector m (a * g) k j = 0 := by
      simp [a, shear_mul_entry, hks, z, div_mul_cancel₀ _ hi]
    have hs : ∀ r, r ≠ i → r ≠ i.swap → vector m (a * g) r j ≠ 0 → r ∈ s.erase k := by
      intro r hri hrs hn
      have hrk : r ≠ k := by rintro rfl; exact hn hz
      apply Finset.mem_erase.mpr
      exact ⟨hrk, supp r hri hrs (by simpa [a, shear_mul_entry, hrs, hrk] using hn)⟩
    obtain ⟨u, hu, hc, he, hp⟩ := ih _ (Finset.erase_ssubset hm)
      (fun _ h => pos _ (Finset.mem_of_mem_erase h)) (a * g) (by rw [hr]; exact hi) hs
    refine ⟨u * a, (radical d).mul_mem hu (shear_mem _ (pos k hm) _), ?_⟩
    unfold ReducesColumn
    rw [mul_assoc]
    exact ⟨hc, fun b => (he b).trans (hr b), fun r l p => hp r l (p.shear_preserves hki hi hk z)⟩
  · refine ⟨1, (radical d).one_mem, ?_⟩
    unfold ReducesColumn
    rw [one_mul]
    exact ⟨single_of_pair hi (fun k he hs => Classical.byContradiction fun hn => h ⟨k, he, hs, hn⟩),
      fun _ => rfl, fun _ _ p => p⟩

theorem degree_tie (i k : Index m) (he : EllipticFiltration.grade i = EllipticFiltration.grade k) :
    k = i ∨ k = i.swap := by
  rcases i with (_ | i) | (_ | i) <;> rcases k with (_ | k) | (_ | k) <;>
    simp [EllipticFiltration.grade, EllipticWord.level, Fin.ext_iff] at * <;> omega

/-- The two central axes are the only possible tie, and their mutual entry
is determined by isotropy once the other entries have been cleared. -/
theorem reduce_column {d : Index m → ℤ} (tie : ∀ a b, d a = d b → b = a ∨ b = a.swap)
    (hi : vector m g i j ≠ 0) (hmin : ∀ k, vector m g k j ≠ 0 → d i ≤ d k) :
    ∃ u ∈ radical d, ReducesColumn g i j u := by
  refine reduce_on (Finset.univ.filter fun k => d i < d k) (fun _ h => (Finset.mem_filter.mp h).2)
    g hi ?_
  intro k he hs hk
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (hmin k hk)
    (fun eq => (tie i k eq).elim he hs)⟩

end Langlands.Endoscopy.Real.EllipticClifford

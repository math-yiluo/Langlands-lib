import Langlands.GroupScheme.Unipotent.UnitriangularEquations

/-!
# The superdiagonal filtration and the truncated exponential

For `a, b` strictly upper triangular and `wa, wb` supported on the superdiagonals of index at
least `k ≥ 1`, the truncated exponential and logarithm satisfy

`log (exp (a + wa) exp (b + wb)) ≡ log (exp a exp b) + wa + wb (mod nfilt (k + 1))`.
-/

noncomputable section

namespace Langlands.GroupScheme.Unipotent

open Finset
open scoped Nat

variable {R : Type*} [CommRing R] {n : ℕ}

theorem eq_zero_of_mem_nfilt_of_le_one {k : ℕ} (hk : 1 ≤ k) (hn : n ≤ 1)
    {Y : Matrix (Fin n) (Fin n) R} (hY : Y ∈ nfilt R n k) : Y = 0 := by
  ext i j
  have := i.isLt
  have := j.isLt
  exact hY i j (by omega)

private theorem pow_succ_sub_pow_succ (Y w : Matrix (Fin n) (Fin n) R) (m : ℕ) :
    (Y + w) ^ (m + 1) - Y ^ (m + 1) = ((Y + w) ^ m - Y ^ m) * (Y + w) + Y ^ m * w := by
  simp only [pow_succ, sub_mul, mul_add]
  abel

/-- Perturbing a strictly upper triangular matrix inside `nfilt k` perturbs its powers inside
`nfilt k`. -/
theorem pow_add_sub_pow_mem_nfilt {k : ℕ} (hk : 1 ≤ k) {Y w : Matrix (Fin n) (Fin n) R}
    (hY : Y ∈ nfilt R n 1) (hw : w ∈ nfilt R n k) (m : ℕ) :
    (Y + w) ^ m - Y ^ m ∈ nfilt R n k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ_sub_pow_succ]
    exact add_mem (nfilt_anti (Nat.le_succ k)
      (mul_mem_nfilt_of_right ih (add_mem hY (nfilt_anti hk hw))))
      (nfilt_anti (Nat.le_add_left k m) (mul_mem_nfilt (pow_mem_nfilt hY m) hw))

/-- From the second power on, the perturbation of the powers lies in `nfilt (k + 1)`. -/
theorem pow_add_sub_pow_mem_nfilt_succ {k : ℕ} (hk : 1 ≤ k) {Y w : Matrix (Fin n) (Fin n) R}
    (hY : Y ∈ nfilt R n 1) (hw : w ∈ nfilt R n k) {m : ℕ} (hm : 2 ≤ m) :
    (Y + w) ^ m - Y ^ m ∈ nfilt R n (k + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [pow_succ_sub_pow_succ]
  exact add_mem (mul_mem_nfilt_of_right (pow_add_sub_pow_mem_nfilt hk hY hw m)
      (add_mem hY (nfilt_anti hk hw)))
    (nfilt_anti (by omega) (mul_mem_nfilt (pow_mem_nfilt hY m) hw))

variable {F : Type*} [Field F] [Algebra F R]

/-- A truncated power series is perturbed by its linear term, modulo `nfilt (k + 1)`. -/
theorem series_perturb_mem_nfilt {k : ℕ} (hk : 1 ≤ k) {Y w : Matrix (Fin n) (Fin n) R}
    (hY : Y ∈ nfilt R n 1) (hw : w ∈ nfilt R n k) (c : ℕ → F) (N : ℕ) :
    ∑ i ∈ range N, c i • (Y + w) ^ i - ∑ i ∈ range N, c i • Y ^ i -
      (if 1 ∈ range N then c 1 • w else 0) ∈ nfilt R n (k + 1) := by
  classical
  rw [← sum_ite_eq' (range N) 1 (fun _ => c 1 • w), ← sum_sub_distrib, ← sum_sub_distrib]
  refine Submodule.sum_mem _ fun i _ => ?_
  rcases Nat.lt_or_ge i 2 with hi | hi
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · simp
    · simp
  · simp only [show i ≠ 1 by omega, ↓reduceIte, sub_zero, ← smul_sub]
    exact smul_mem_nfilt _ (pow_add_sub_pow_mem_nfilt_succ hk hY hw hi)

/-- The truncated exponential is perturbed by the perturbation itself, modulo
`nfilt (k + 1)`. -/
theorem uexp_perturb_mem_nfilt {k : ℕ} (hk : 1 ≤ k) {Y w : Matrix (Fin n) (Fin n) R}
    (hY : Y ∈ nfilt R n 1) (hw : w ∈ nfilt R n k) :
    uexp F n (Y + w) - uexp F n Y - w ∈ nfilt R n (k + 1) := by
  rcases Nat.lt_or_ge 1 n with hn | hn
  · have h := series_perturb_mem_nfilt (F := F) hk hY hw (fun i => ((i ! : F)⁻¹)) n
    simp only [mem_range.2 hn, ↓reduceIte, Nat.factorial_one, Nat.cast_one, inv_one,
      one_smul] at h
    exact h
  · rw [eq_zero_of_mem_nfilt_of_le_one hk hn hw, add_zero, sub_self, sub_zero]
    exact Submodule.zero_mem _

/-- The truncated logarithm is perturbed by the perturbation itself, modulo
`nfilt (k + 1)`. -/
theorem ulog_perturb_mem_nfilt {k : ℕ} (hk : 1 ≤ k) {g w : Matrix (Fin n) (Fin n) R}
    (hg : g - 1 ∈ nfilt R n 1) (hw : w ∈ nfilt R n k) :
    ulog F n (g + w) - ulog F n g - w ∈ nfilt R n (k + 1) := by
  rcases Nat.lt_or_ge 1 n with hn | hn
  · have h := series_perturb_mem_nfilt (F := F) hk hg hw
      (fun i => (-1 : F) ^ (i + 1) / i) n
    have e : g + w - 1 = g - 1 + w := by abel
    simp only [mem_range.2 hn, ↓reduceIte] at h
    norm_num at h
    simpa only [ulog, e] using h
  · rw [eq_zero_of_mem_nfilt_of_le_one hk hn hw, add_zero, sub_self, sub_zero]
    exact Submodule.zero_mem _

/-- The coordinate of a product of exponentials is perturbed additively, modulo
`nfilt (k + 1)`. -/
theorem ulog_uexp_mul_perturb_mem_nfilt {k : ℕ} (hk : 1 ≤ k)
    {a b wa wb : Matrix (Fin n) (Fin n) R} (ha : a ∈ nfilt R n 1) (hb : b ∈ nfilt R n 1)
    (hwa : wa ∈ nfilt R n k) (hwb : wb ∈ nfilt R n k) :
    ulog F n (uexp F n (a + wa) * uexp F n (b + wb)) - ulog F n (uexp F n a * uexp F n b) -
      (wa + wb) ∈ nfilt R n (k + 1) := by
  set ea := uexp F n a
  set eb := uexp F n b
  set δa := uexp F n (a + wa) - ea
  set δb := uexp F n (b + wb) - eb
  have hδa : δa - wa ∈ nfilt R n (k + 1) := uexp_perturb_mem_nfilt hk ha hwa
  have hδb : δb - wb ∈ nfilt R n (k + 1) := uexp_perturb_mem_nfilt hk hb hwb
  have hδa' : δa ∈ nfilt R n k := by
    have := add_mem (nfilt_anti (Nat.le_succ k) hδa) hwa
    rwa [sub_add_cancel] at this
  have hδb' : δb ∈ nfilt R n k := by
    have := add_mem (nfilt_anti (Nat.le_succ k) hδb) hwb
    rwa [sub_add_cancel] at this
  have hea : ea - 1 ∈ nfilt R n 1 := uexp_sub_one_mem_nfilt ha
  have heb : eb - 1 ∈ nfilt R n 1 := uexp_sub_one_mem_nfilt hb
  set w' := δa * eb + ea * δb + δa * δb
  have hprod : uexp F n (a + wa) * uexp F n (b + wb) = ea * eb + w' := by
    have e1 : uexp F n (a + wa) = ea + δa := by simp [δa]
    have e2 : uexp F n (b + wb) = eb + δb := by simp [δb]
    rw [e1, e2]
    simp only [w', add_mul, mul_add]
    abel
  have hw'w : w' - (wa + wb) ∈ nfilt R n (k + 1) := by
    have e : w' - (wa + wb) = (δa - wa) + (δb - wb) + δa * (eb - 1) + (ea - 1) * δb +
        δa * δb := by
      simp only [w', mul_sub, sub_mul, mul_one, one_mul]
      abel
    rw [e]
    refine add_mem (add_mem (add_mem (add_mem hδa hδb) (mul_mem_nfilt_of_right hδa' heb))
      (mul_mem_nfilt_of_left hea hδb')) ?_
    exact nfilt_anti (by omega) (mul_mem_nfilt hδa' hδb')
  have hw' : w' ∈ nfilt R n k := by
    have := add_mem (nfilt_anti (Nat.le_succ k) hw'w) (add_mem hwa hwb)
    rwa [sub_add_cancel] at this
  have hg : ea * eb - 1 ∈ nfilt R n 1 := by
    have e : ea * eb - 1 = (ea - 1) + (eb - 1) + (ea - 1) * (eb - 1) := by
      simp only [mul_sub, sub_mul, mul_one, one_mul]
      abel
    rw [e]
    exact add_mem (add_mem hea heb) (nfilt_anti (by omega) (mul_mem_nfilt hea heb))
  have hlog := ulog_perturb_mem_nfilt (F := F) hk hg hw'
  rw [hprod]
  have e : ulog F n (ea * eb + w') - ulog F n (ea * eb) - (wa + wb) =
      (ulog F n (ea * eb + w') - ulog F n (ea * eb) - w') + (w' - (wa + wb)) := by abel
  rw [e]
  exact add_mem hlog hw'w

end Langlands.GroupScheme.Unipotent

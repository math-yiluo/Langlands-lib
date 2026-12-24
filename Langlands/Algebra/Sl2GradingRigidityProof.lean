import Langlands.Algebra.Sl2GradingRigidity
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Proof of the rigidity of `sl₂`-adapted integer gradings

This file proves `Langlands.Algebra.Sl2GradingRigidityStatement` as
`Langlands.Algebra.sl2GradingRigidity`. The key step,
`Langlands.Algebra.IsSl2Grading.eq_zero_of_raise_eq_zero`, shows that no nonzero vector of
negative degree is killed by `e`, using the `sl₂` identity
`e f^{j+1} v = (j + 1)(n - j) f^j v` for a vector `v` of degree `n` killed by `e`
(`Langlands.Algebra.IsSl2Grading.raise_pow_lower`). -/

universe u v

namespace Langlands.Algebra

variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]

namespace IsSl2Grading

variable {A B : ℤ → Submodule K V} {h e f : Module.End K V} {M : ℕ}

/-- Reversing the degrees exchanges the roles of `e` and `f` and replaces `h` by `-h`. -/
theorem reverse (hA : IsSl2Grading A h e f M) : IsSl2Grading (fun n ↦ A (-n)) (-h) f e M where
  total := by
    rw [← top_le_iff, ← hA.total]
    exact iSup_le fun i ↦ le_iSup_of_le (-i) (by simp)
  independent := hA.independent.comp neg_injective
  bounded n hn := hA.bounded (-n) (by simpa using hn)
  cartan n x hx := by
    simp [hA.cartan (-n) x hx]
  raise n x hx := by
    show f x ∈ A (-(n + 2))
    rw [show -(n + 2) = -n - 2 by ring]
    exact hA.lower (-n) x hx
  lower n x hx := by
    show e x ∈ A (-(n - 2))
    rw [show -(n - 2) = -n + 2 by ring]
    exact hA.raise (-n) x hx

theorem pow_raise_mem (hA : IsSl2Grading A h e f M) {n : ℤ} {x : V} (hx : x ∈ A n) (r : ℕ) :
    (e ^ r) x ∈ A (n + 2 * r) := by
  induction r with
  | zero => simpa using hx
  | succ r ih =>
    rw [pow_succ', Module.End.mul_apply]
    have hm := hA.raise _ _ ih
    rwa [show n + 2 * (r : ℤ) + 2 = n + 2 * ((r + 1 : ℕ) : ℤ) by push_cast; ring] at hm

theorem pow_lower_mem (hA : IsSl2Grading A h e f M) {n : ℤ} {x : V} (hx : x ∈ A n) (r : ℕ) :
    (f ^ r) x ∈ A (n - 2 * r) := by
  induction r with
  | zero => simpa using hx
  | succ r ih =>
    rw [pow_succ', Module.End.mul_apply]
    have hm := hA.lower _ _ ih
    rwa [show n - 2 * (r : ℤ) - 2 = n - 2 * ((r + 1 : ℕ) : ℤ) by push_cast; ring] at hm

/-- The raising operator on the lowering string of a vector killed by `e`. -/
theorem raise_pow_lower (hA : IsSl2Grading A h e f M) (hef : ∀ x, e (f x) - f (e x) = h x)
    {n : ℤ} {x : V} (hx : x ∈ A n) (he : e x = 0) (j : ℕ) :
    e ((f ^ (j + 1)) x) = (((j : K) + 1) * ((n : K) - j)) • (f ^ j) x := by
  induction j with
  | zero =>
    have hc := hef x
    rw [he, map_zero, sub_zero, hA.cartan n x hx] at hc
    simpa using hc
  | succ j ih =>
    have hmem : (f ^ (j + 1)) x ∈ A (n - 2 * ((j + 1 : ℕ) : ℤ)) := hA.pow_lower_mem hx (j + 1)
    have hc := hef ((f ^ (j + 1)) x)
    rw [hA.cartan _ _ hmem, ih, map_smul, sub_eq_iff_eq_add] at hc
    have hf : f ((f ^ j) x) = (f ^ (j + 1)) x := by
      rw [pow_succ' f j, Module.End.mul_apply]
    rw [pow_succ' f (j + 1), Module.End.mul_apply, hc, hf, ← add_smul]
    congr 1
    push_cast
    ring

/-- No nonzero vector of negative degree is killed by `e`. -/
theorem eq_zero_of_raise_eq_zero (hA : IsSl2Grading A h e f M)
    (hef : ∀ x, e (f x) - f (e x) = h x) (hM : ∀ n : ℕ, 0 < n → n ≤ M → (n : K) ≠ 0)
    {c : ℤ} (hc : c < 0) {x : V} (hx : x ∈ A c) (he : e x = 0) : x = 0 := by
  by_contra hx0
  have hcM : |c| ≤ M := by
    by_contra hlt
    exact hx0 (by rwa [hA.bounded c (not_le.mp hlt), Submodule.mem_bot] at hx)
  have hex : ∃ j : ℕ, (f ^ j) x = 0 := by
    refine ⟨M + 1, ?_⟩
    have hm := hA.pow_lower_mem hx (M + 1)
    rwa [hA.bounded (c - 2 * ((M + 1 : ℕ) : ℤ)) (lt_abs.mpr (Or.inr (by omega))),
      Submodule.mem_bot] at hm
  obtain ⟨j, hj, hj'⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists
    (p := fun j ↦ (f ^ j) x = 0) (by simpa using hx0) hex
  have hbound : -(M : ℤ) ≤ c - 2 * j := by
    by_contra hout
    have hm := hA.pow_lower_mem hx j
    rw [hA.bounded (c - 2 * (j : ℤ)) (lt_abs.mpr (Or.inr (by omega))),
      Submodule.mem_bot] at hm
    exact hj hm
  have hrel := hA.raise_pow_lower hef hx he j
  rw [hj', map_zero] at hrel
  obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = j - c := ⟨(j - c).toNat, Int.toNat_of_nonneg (by omega)⟩
  have h₁ : (j : K) + 1 ≠ 0 := by
    have := hM (j + 1) (by omega) (by rw [abs_of_neg hc] at hcM; omega)
    simpa using this
  have h₂ : (c : K) - j ≠ 0 := by
    have hdK : ((d : ℤ) : K) = (j : K) - c := by
      rw [hd]
      push_cast
      ring
    have := hM d (by omega) (by rw [abs_of_neg hc] at hcM; omega)
    intro h0
    apply this
    have : (d : K) = -((c : K) - j) := by
      rw [← Int.cast_natCast, hdK]
      ring
    rw [this, h0, neg_zero]
  exact (smul_ne_zero (mul_ne_zero h₁ h₂) hj) hrel.symm

/-- No nonzero vector of positive degree is killed by `f`. -/
theorem eq_zero_of_lower_eq_zero (hA : IsSl2Grading A h e f M)
    (hef : ∀ x, e (f x) - f (e x) = h x) (hM : ∀ n : ℕ, 0 < n → n ≤ M → (n : K) ≠ 0)
    {c : ℤ} (hc : 0 < c) {x : V} (hx : x ∈ A c) (hf : f x = 0) : x = 0 := by
  have hef' : ∀ x, f (e x) - e (f x) = (-h) x := fun x ↦ by
    rw [LinearMap.neg_apply, ← hef x, neg_sub]
  exact hA.reverse.eq_zero_of_raise_eq_zero hef' hM (c := -c) (by omega) (by simpa using hx) hf

/-- A power of `e` is injective on a degree as long as all intermediate degrees are negative. -/
theorem eq_zero_of_pow_raise_eq_zero (hA : IsSl2Grading A h e f M)
    (hef : ∀ x, e (f x) - f (e x) = h x) (hM : ∀ n : ℕ, 0 < n → n ≤ M → (n : K) ≠ 0) :
    ∀ (a : ℕ) (c : ℤ) (x : V), x ∈ A c → c + 2 * a < 2 → (e ^ a) x = 0 → x = 0
  | 0, c, x, _, _, h0 => by simpa using h0
  | a + 1, c, x, hx, hca, h0 => by
    have hex : e x = 0 := eq_zero_of_pow_raise_eq_zero hA hef hM a _ _ (hA.raise c x hx)
      (by push_cast at hca; omega) (by rwa [pow_succ, Module.End.mul_apply] at h0)
    exact hA.eq_zero_of_raise_eq_zero hef hM (by push_cast at hca; omega) hx hex

/-- A power of `f` is injective on a degree as long as all intermediate degrees are positive. -/
theorem eq_zero_of_pow_lower_eq_zero (hA : IsSl2Grading A h e f M)
    (hef : ∀ x, e (f x) - f (e x) = h x) (hM : ∀ n : ℕ, 0 < n → n ≤ M → (n : K) ≠ 0) :
    ∀ (b : ℕ) (c : ℤ) (x : V), x ∈ A c → -2 < c - 2 * b → (f ^ b) x = 0 → x = 0
  | 0, c, x, _, _, h0 => by simpa using h0
  | b + 1, c, x, hx, hcb, h0 => by
    have hfx : f x = 0 := eq_zero_of_pow_lower_eq_zero hA hef hM b _ _ (hA.lower c x hx)
      (by push_cast at hcb; omega) (by rwa [pow_succ, Module.End.mul_apply] at h0)
    exact hA.eq_zero_of_lower_eq_zero hef hM (by push_cast at hcb; omega) hx hfx

section Components

variable (w : ℤ →₀ V)

/-- If a power of `e` kills a vector, its components in low degrees vanish. -/
theorem component_eq_zero_of_pow_raise (hB : IsSl2Grading B h e f M)
    (hef : ∀ x, e (f x) - f (e x) = h x) (hM : ∀ n : ℕ, 0 < n → n ≤ M → (n : K) ≠ 0)
    (hw : ∀ j, w j ∈ B j) {a : ℕ} (hva : (e ^ a) (w.sum fun _ x ↦ x) = 0) {j : ℤ}
    (hj : j + 2 * a < 2) : w j = 0 := by
  classical
  have hind : iSupIndep (fun i ↦ B (i + 2 * (a : ℤ))) :=
    hB.independent.comp (f := fun i ↦ i + 2 * (a : ℤ)) (fun _ _ he ↦ add_right_cancel he)
  simp only [Finsupp.sum, map_sum] at hva
  have hzero := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp hind w.support
    (fun i ↦ (e ^ a) (w i)) (fun i _ ↦ hB.pow_raise_mem (hw i) a) hva
  by_cases hjs : j ∈ w.support
  · exact hB.eq_zero_of_pow_raise_eq_zero hef hM a j (w j) (hw j) hj (hzero j hjs)
  · simpa using hjs

/-- If a power of `f` kills a vector, its components in high degrees vanish. -/
theorem component_eq_zero_of_pow_lower (hB : IsSl2Grading B h e f M)
    (hef : ∀ x, e (f x) - f (e x) = h x) (hM : ∀ n : ℕ, 0 < n → n ≤ M → (n : K) ≠ 0)
    (hw : ∀ j, w j ∈ B j) {b : ℕ} (hvb : (f ^ b) (w.sum fun _ x ↦ x) = 0) {j : ℤ}
    (hj : -2 < j - 2 * b) : w j = 0 := by
  classical
  have hind : iSupIndep (fun i ↦ B (i - 2 * (b : ℤ))) :=
    hB.independent.comp (f := fun i ↦ i - 2 * (b : ℤ)) (fun _ _ he ↦ sub_left_inj.mp he)
  simp only [Finsupp.sum, map_sum] at hvb
  have hzero := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp hind w.support
    (fun i ↦ (f ^ b) (w i)) (fun i _ ↦ hB.pow_lower_mem (hw i) b) hvb
  by_cases hjs : j ∈ w.support
  · exact hB.eq_zero_of_pow_lower_eq_zero hef hM b j (w j) (hw j) hj (hzero j hjs)
  · simpa using hjs

/-- An eigenvector of `h` has no components in degrees with a different eigenvalue. -/
theorem component_eq_zero_of_cartan (hB : IsSl2Grading B h e f M) (hw : ∀ j, w j ∈ B j)
    {μ : K} (hv : h (w.sum fun _ x ↦ x) = μ • (w.sum fun _ x ↦ x)) {j : ℤ}
    (hj : (j : K) ≠ μ) : w j = 0 := by
  classical
  have hsum : ∑ k ∈ w.support, ((k : K) - μ) • w k = 0 := by
    have h0 : h (w.sum fun _ x ↦ x) - μ • (w.sum fun _ x ↦ x) = 0 := by rw [hv, sub_self]
    simp only [Finsupp.sum, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib] at h0
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans h0
    rw [hB.cartan k _ (hw k), sub_smul]
  have hzero := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp hB.independent w.support
    (fun k ↦ ((k : K) - μ) • w k) (fun k _ ↦ Submodule.smul_mem _ _ (hw k)) hsum
  by_cases hjs : j ∈ w.support
  · rcases smul_eq_zero.mp (hzero j hjs) with h0 | h0
    · exact absurd (sub_eq_zero.mp h0) hj
    · exact h0
  · simpa using hjs

end Components

/-- Two distinct integers of absolute value at most `M` with the same image in `K` differ by
more than `M`. -/
theorem lt_sub_of_cast_eq (hM : ∀ n : ℕ, 0 < n → n ≤ M → (n : K) ≠ 0) {i j : ℤ}
    (hji : j < i) (hK : (j : K) = (i : K)) : (M : ℤ) < i - j := by
  by_contra hle
  obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = i - j := ⟨(i - j).toNat, Int.toNat_of_nonneg (by omega)⟩
  apply hM d (by omega) (by omega)
  have hdK : ((d : ℤ) : K) = (i : K) - j := by
    rw [hd]
    push_cast
    ring
  rw [← Int.cast_natCast, hdK, hK, sub_self]

/-- Each degree of an adapted grading lies in the corresponding degree of any other adapted
grading. -/
theorem le_of_isSl2Grading (hA : IsSl2Grading A h e f M) (hB : IsSl2Grading B h e f M)
    (hef : ∀ x, e (f x) - f (e x) = h x) (hM : ∀ n : ℕ, 0 < n → n ≤ M → (n : K) ≠ 0) (i : ℤ) :
    A i ≤ B i := by
  intro v hv
  by_cases hiM : (M : ℤ) < |i|
  · rw [hA.bounded i hiM, Submodule.mem_bot] at hv
    rw [hv]
    exact Submodule.zero_mem _
  have hiM' := abs_le.mp (not_lt.mp hiM)
  obtain ⟨w, hw, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp B v).mp
    (by rw [hB.total]; exact Submodule.mem_top)
  have hcomp : ∀ j, j ≠ i → w j = 0 := by
    intro j hji
    by_cases hK : (j : K) = (i : K)
    · rcases lt_or_gt_of_ne hji with hlt | hgt
      · have hij := lt_sub_of_cast_eq hM hlt hK
        obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = M - i :=
          ⟨((M : ℤ) - i).toNat, Int.toNat_of_nonneg (by omega)⟩
        have hm := hA.pow_raise_mem hv (d / 2 + 1)
        rw [hA.bounded (i + 2 * ((d / 2 + 1 : ℕ) : ℤ)) (lt_abs.mpr (Or.inl (by omega))),
          Submodule.mem_bot] at hm
        exact hB.component_eq_zero_of_pow_raise w hef hM hw hm (by omega)
      · have hij := lt_sub_of_cast_eq hM hgt hK.symm
        obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = M + i :=
          ⟨((M : ℤ) + i).toNat, Int.toNat_of_nonneg (by omega)⟩
        have hm := hA.pow_lower_mem hv (d / 2 + 1)
        rw [hA.bounded (i - 2 * ((d / 2 + 1 : ℕ) : ℤ)) (lt_abs.mpr (Or.inr (by omega))),
          Submodule.mem_bot] at hm
        exact hB.component_eq_zero_of_pow_lower w hef hM hw hm (by omega)
    · exact hB.component_eq_zero_of_cartan w hw (hA.cartan i _ hv) hK
  rw [Finsupp.sum_eq_single i (fun b _ hb ↦ hcomp b hb) (fun _ ↦ rfl)]
  exact hw i

/-- **Rigidity.** Two integer gradings adapted to the same `sl₂`-triple, supported in `[-M, M]`
with `1, …, M` nonzero in the field, coincide. -/
theorem eq_of_isSl2Grading (hA : IsSl2Grading A h e f M) (hB : IsSl2Grading B h e f M)
    (hef : ∀ x, e (f x) - f (e x) = h x) (hM : ∀ n : ℕ, 0 < n → n ≤ M → (n : K) ≠ 0) :
    A = B :=
  funext fun i ↦ le_antisymm (hA.le_of_isSl2Grading hB hef hM i)
    (hB.le_of_isSl2Grading hA hef hM i)

/-- A vector killed by `e` on which `h` acts by a negative integer `c` vanishes, provided
`1, …, M - c` are nonzero in the field. -/
theorem eq_zero_of_raise_eq_zero_of_cartan (hA : IsSl2Grading A h e f M)
    (hef : ∀ x, e (f x) - f (e x) = h x) {c : ℤ} (hc : c < 0)
    (hM : ∀ n : ℕ, 0 < n → (n : ℤ) ≤ M - c → (n : K) ≠ 0) {z : V} (he : e z = 0)
    (hz : h z = (c : K) • z) : z = 0 := by
  have hM' : ∀ n : ℕ, 0 < n → n ≤ M → (n : K) ≠ 0 := fun n hn hnM ↦ hM n hn (by omega)
  obtain ⟨w, hw, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp A z).mp
    (by rw [hA.total]; exact Submodule.mem_top)
  have hcomp : ∀ j, w j = 0 := by
    intro j
    rcases lt_or_ge j 0 with hneg | hnn
    · exact hA.component_eq_zero_of_pow_raise w hef hM' hw (a := 1) (by simpa using he)
        (by omega)
    · by_cases hjM : (M : ℤ) < |j|
      · have := hw j
        rwa [hA.bounded j hjM, Submodule.mem_bot] at this
      have hjM' := abs_le.mp (not_lt.mp hjM)
      refine hA.component_eq_zero_of_cartan w hw hz ?_
      intro hK
      obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = M - c :=
        ⟨((M : ℤ) - c).toNat, Int.toNat_of_nonneg (by omega)⟩
      have hij := lt_sub_of_cast_eq (M := d) (fun n hn hnM ↦ hM n hn (by omega))
        (show c < j by omega) hK.symm
      omega
  simp only [Finsupp.sum]
  exact Finset.sum_eq_zero fun j _ ↦ hcomp j

end IsSl2Grading

/-- **Rigidity of `sl₂`-adapted integer gradings**: two integer gradings supported in
`[-M, M]` and adapted to the same `h, e, f` with `e f - f e = h` coincide when `1, …, M` are
nonzero in the field. -/
theorem sl2GradingRigidity : Sl2GradingRigidityStatement.{u, v} :=
  fun _ _ _ _ _ _ _ _ _ _ _ hA hB hef hM ↦ hA.eq_of_isSl2Grading hB hef hM

end Langlands.Algebra

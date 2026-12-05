import Langlands.LinearAlgebra.FiniteCartanClassification

/-!
# Symmetrizers and odd entries of the non-symplectic Cartan matrices

For the bilinear torus cover one needs, for an indecomposable finite Cartan matrix `M` of rank
at least two which is not of symplectic type `C_n`:

* a symmetrizer `Q` (`Q_i M_{ij} = Q_j M_{ji}`) whose value is `1` except at short indices
  (`ShortIdx`): indices `i` with `|M_{ij}| < |M_{ji}|` for some `j`, or joined by a simple bond
  (`M_{ij} = M_{ji} = -1`) to a short index;
* an odd entry in every row.

Both are read off the classification of finite Cartan matrices
(`Langlands.LinearAlgebra.finiteCartanClassification`) family by family. The matrix `B_2` is
`C_2` after exchanging the two indices, so it is excluded together with the symplectic types.
-/

namespace Langlands.Covering.BrylinskiDeligne.MatsumotoExtension

open Langlands.LinearAlgebra Langlands.LinearAlgebra.FiniteCartanMatrix

universe u

/-- Short indices of an integral matrix: an index `i` with `|M_{ij}| < |M_{ji}|` for some `j`,
or joined by a simple bond (`M_{ij} = M_{ji} = -1`) to a short index. For a Cartan matrix these
are short simple roots: a simple bond joins two simple roots that are conjugate under the Weyl
group. -/
inductive ShortIdx {ι : Type*} (M : Matrix ι ι ℤ) : ι → Prop
  | simple {i j : ι} : (M i j).natAbs < (M j i).natAbs → ShortIdx M i
  | bond {i j : ι} : M i j = -1 → M j i = -1 → ShortIdx M j → ShortIdx M i

/-- The data of a non-symplectic Cartan matrix used by the bilinear torus cover. -/
def CartanData {ι : Type*} (M : Matrix ι ι ℤ) : Prop :=
  ∃ Q : ι → ℤ, (∀ i j, Q i * M i j = Q j * M j i) ∧ (∀ i, Q i ≠ 1 → ShortIdx M i) ∧
    ∀ i, ∃ j, Odd (M i j)

theorem ShortIdx.of_hasCartanMatrix {ι : Type*} {M : Matrix ι ι ℤ} {n : ℕ}
    {N : Matrix (Fin n) (Fin n) ℤ} (e : ι ≃ Fin n) (he : ∀ i j, M i j = N (e i) (e j))
    {i : Fin n} (h : ShortIdx N i) : ShortIdx M (e.symm i) := by
  induction h with
  | simple hlt =>
    exact ShortIdx.simple (j := e.symm _) (by simpa [he] using hlt)
  | bond h1 h2 _ ih =>
    exact ShortIdx.bond (j := e.symm _) (by simpa [he] using h1) (by simpa [he] using h2) ih

theorem CartanData.of_hasCartanMatrix {ι : Type*} {M : Matrix ι ι ℤ} {n : ℕ}
    {N : Matrix (Fin n) (Fin n) ℤ} (h : HasCartanMatrix M N) (hN : CartanData N) :
    CartanData M := by
  obtain ⟨e, he⟩ := h
  obtain ⟨Q, hS, hL, hO⟩ := hN
  refine ⟨Q ∘ e, fun i j => by simp only [Function.comp_apply, he]; exact hS _ _,
    fun i hi => ?_, fun i => ?_⟩
  · have := ShortIdx.of_hasCartanMatrix e he (hL (e i) hi)
    simpa using this
  · obtain ⟨j, hj⟩ := hO (e i)
    exact ⟨e.symm j, by simpa [he] using hj⟩

theorem odd_neg_one : Odd (-1 : ℤ) := ⟨-1, by ring⟩

theorem odd_neg_three : Odd (-3 : ℤ) := ⟨-2, by ring⟩

theorem odd_of_eq_neg_one {x : ℤ} (h : x = -1) : Odd x := h ▸ odd_neg_one

theorem odd_of_eq_neg_three {x : ℤ} (h : x = -3) : Odd x := h ▸ odd_neg_three

theorem cartanData_A (n : ℕ) (hn : 2 ≤ n) : CartanData (CartanMatrix.A n) := by
  refine ⟨1, fun i j => ?_, fun i hi => absurd rfl hi, fun i => ?_⟩
  · simp only [Pi.one_apply, one_mul, CartanMatrix.A, Matrix.of_apply, Fin.ext_iff]
    split_ifs <;> omega
  · by_cases h0 : i.val = 0
    · refine ⟨⟨1, by omega⟩, ?_⟩
      have : CartanMatrix.A n i ⟨1, by omega⟩ = -1 := by
        simp only [CartanMatrix.A, Matrix.of_apply, Fin.ext_iff]
        split_ifs <;> omega
      rw [this]; exact odd_neg_one
    · refine ⟨⟨i.val - 1, by omega⟩, ?_⟩
      have : CartanMatrix.A n i ⟨i.val - 1, by omega⟩ = -1 := by
        simp only [CartanMatrix.A, Matrix.of_apply, Fin.ext_iff]
        split_ifs <;> omega
      rw [this]; exact odd_neg_one

theorem cartanData_B (n : ℕ) (hn : 3 ≤ n) : CartanData (CartanMatrix.B n) := by
  refine ⟨fun i => if i.val = n - 1 then 2 else 1, fun i j => ?_, fun i hi => ?_, fun i => ?_⟩
  · simp only [CartanMatrix.B, Matrix.of_apply, Fin.ext_iff]
    split_ifs <;> omega
  · have hi' : i.val = n - 1 := by
      by_contra h
      simp [h] at hi
    refine ShortIdx.simple (j := ⟨n - 2, by omega⟩) ?_
    have h1 : CartanMatrix.B n i ⟨n - 2, by omega⟩ = -1 := by
      simp only [CartanMatrix.B, Matrix.of_apply, Fin.ext_iff]
      split_ifs <;> omega
    have h2 : CartanMatrix.B n ⟨n - 2, by omega⟩ i = -2 := by
      simp only [CartanMatrix.B, Matrix.of_apply, Fin.ext_iff]
      split_ifs <;> omega
    rw [h1, h2]
    decide
  · by_cases h0 : i.val = 0
    · refine ⟨⟨1, by omega⟩, ?_⟩
      have : CartanMatrix.B n i ⟨1, by omega⟩ = -1 := by
        simp only [CartanMatrix.B, Matrix.of_apply, Fin.ext_iff]
        split_ifs <;> omega
      rw [this]; exact odd_neg_one
    · refine ⟨⟨i.val - 1, by omega⟩, ?_⟩
      have : CartanMatrix.B n i ⟨i.val - 1, by omega⟩ = -1 := by
        simp only [CartanMatrix.B, Matrix.of_apply, Fin.ext_iff]
        split_ifs <;> omega
      rw [this]; exact odd_neg_one

theorem cartanData_D (n : ℕ) (hn : 4 ≤ n) : CartanData (CartanMatrix.D n) := by
  refine ⟨1, fun i j => ?_, fun i hi => absurd rfl hi, fun i => ?_⟩
  · simp only [Pi.one_apply, one_mul, CartanMatrix.D, Matrix.of_apply, Fin.ext_iff]
    split_ifs <;> omega
  · by_cases h0 : i.val = 0
    · refine ⟨⟨1, by omega⟩, ?_⟩
      have : CartanMatrix.D n i ⟨1, by omega⟩ = -1 := by
        simp only [CartanMatrix.D, Matrix.of_apply, Fin.ext_iff]
        split_ifs <;> omega
      rw [this]; exact odd_neg_one
    · by_cases h1 : i.val + 2 < n
      · refine ⟨⟨i.val - 1, by omega⟩, ?_⟩
        have : CartanMatrix.D n i ⟨i.val - 1, by omega⟩ = -1 := by
          simp only [CartanMatrix.D, Matrix.of_apply, Fin.ext_iff]
          split_ifs <;> omega
        rw [this]; exact odd_neg_one
      · refine ⟨⟨n - 3, by omega⟩, ?_⟩
        have : CartanMatrix.D n i ⟨n - 3, by omega⟩ = -1 := by
          simp only [CartanMatrix.D, Matrix.of_apply, Fin.ext_iff]
          split_ifs <;> omega
        rw [this]; exact odd_neg_one

set_option linter.unusedSimpArgs false in
theorem cartanData_E (n : ℕ) (hn : 4 ≤ n) : CartanData (CartanMatrix.E n) := by
  refine ⟨1, fun i j => ?_, fun i hi => absurd rfl hi, fun i => ?_⟩
  · simp only [Pi.one_apply, one_mul, CartanMatrix.E, Matrix.of_apply, Fin.ext_iff]
    split_ifs <;> omega
  · obtain ⟨j, hj⟩ : ∃ j : Fin n, CartanMatrix.E n i j = -1 := by
      by_cases h0 : i.val = 0
      · refine ⟨⟨2, by omega⟩, ?_⟩
        simp only [CartanMatrix.E, Matrix.of_apply, Fin.ext_iff, true_and, and_true, false_and,
          and_false, false_or, or_false]
        split_ifs <;> omega
      by_cases h1 : i.val = 1
      · refine ⟨⟨3, by omega⟩, ?_⟩
        simp only [CartanMatrix.E, Matrix.of_apply, Fin.ext_iff, true_and, and_true, false_and,
          and_false, false_or, or_false]
        split_ifs <;> omega
      by_cases h2 : i.val = 2
      · refine ⟨⟨0, by omega⟩, ?_⟩
        simp only [CartanMatrix.E, Matrix.of_apply, Fin.ext_iff, true_and, and_true, false_and,
          and_false, false_or, or_false]
        split_ifs <;> omega
      by_cases h3 : i.val = 3
      · refine ⟨⟨1, by omega⟩, ?_⟩
        simp only [CartanMatrix.E, Matrix.of_apply, Fin.ext_iff, true_and, and_true, false_and,
          and_false, false_or, or_false]
        split_ifs <;> omega
      · refine ⟨⟨i.val - 1, by omega⟩, ?_⟩
        simp only [CartanMatrix.E, Matrix.of_apply, Fin.ext_iff, true_and, and_true, false_and,
          and_false, false_or, or_false]
        split_ifs <;> omega
    exact ⟨j, by rw [hj]; exact odd_neg_one⟩

theorem cartanData_F₄ : CartanData CartanMatrix.F₄ := by
  refine ⟨![1, 1, 2, 2], by decide, ?_, ?_⟩
  · intro i hi
    fin_cases i
    · exact absurd rfl hi
    · exact absurd rfl hi
    · exact ShortIdx.simple (j := 1) (by decide)
    · exact ShortIdx.bond (j := 2) (by decide) (by decide) (ShortIdx.simple (j := 1) (by decide))
  · intro i
    fin_cases i
    · exact ⟨1, odd_of_eq_neg_one (by decide)⟩
    · exact ⟨0, odd_of_eq_neg_one (by decide)⟩
    · exact ⟨1, odd_of_eq_neg_one (by decide)⟩
    · exact ⟨2, odd_of_eq_neg_one (by decide)⟩

theorem cartanData_G₂ : CartanData CartanMatrix.G₂ := by
  refine ⟨![1, 3], by decide, ?_, ?_⟩
  · intro i hi
    fin_cases i
    · exact absurd rfl hi
    · exact ShortIdx.simple (j := 0) (by decide)
  · intro i
    fin_cases i
    · exact ⟨1, odd_of_eq_neg_three (by decide)⟩
    · exact ⟨0, odd_of_eq_neg_one (by decide)⟩

theorem hasCartanMatrix_C_two_of_B_two {ι : Type*} {M : Matrix ι ι ℤ}
    (h : HasCartanMatrix M (CartanMatrix.B 2)) : HasCartanMatrix M (CartanMatrix.C 2) := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.trans Fin.revPerm, fun i j => ?_⟩
  rw [he]
  simp only [Equiv.trans_apply]
  generalize e i = a
  generalize e j = c
  fin_cases a <;> fin_cases c <;> decide

/-- The short simple roots of `C_n` are short. -/
theorem shortIdx_C (n : ℕ) (k : Fin n) (hk : k.val + 1 < n) : ShortIdx (CartanMatrix.C n) k := by
  obtain ⟨m, hm⟩ : ∃ m, k.val + 2 + m = n := ⟨n - k.val - 2, by omega⟩
  induction m generalizing k with
  | zero =>
    refine ShortIdx.simple (j := ⟨k.val + 1, hk⟩) ?_
    have h1 : CartanMatrix.C n k ⟨k.val + 1, hk⟩ = -1 := by
      simp only [CartanMatrix.C, Matrix.of_apply, Fin.ext_iff]
      split_ifs <;> omega
    have h2 : CartanMatrix.C n ⟨k.val + 1, hk⟩ k = -2 := by
      simp only [CartanMatrix.C, Matrix.of_apply, Fin.ext_iff]
      split_ifs <;> omega
    rw [h1, h2]
    decide
  | succ m ih =>
    refine ShortIdx.bond (j := ⟨k.val + 1, hk⟩) ?_ ?_ (ih ⟨k.val + 1, hk⟩ (by simp; omega)
      (by simp; omega))
    · simp only [CartanMatrix.C, Matrix.of_apply, Fin.ext_iff]
      split_ifs <;> omega
    · simp only [CartanMatrix.C, Matrix.of_apply, Fin.ext_iff]
      split_ifs <;> omega

/-- **The non-symplectic Cartan data.** An indecomposable finite Cartan matrix of rank at least
two which is not of type `C_n` has a symmetrizer equal to `1` away from witnessed short indices,
and an odd entry in every row. -/
theorem cartanData_of_not_symplectic {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (M : Matrix ι ι ℤ) (hfin : M.IsFiniteCartan) (hind : M.IsIndecomposable)
    (hcard : 2 ≤ Fintype.card ι)
    (hns : ¬ ∃ n : ℕ, 2 ≤ n ∧ HasCartanMatrix M (CartanMatrix.C n)) : CartanData M := by
  have hcardn : ∀ {n : ℕ} {N : Matrix (Fin n) (Fin n) ℤ}, HasCartanMatrix M N → 2 ≤ n := by
    intro n N h
    obtain ⟨e, -⟩ := h
    simpa [Fintype.card_congr e] using hcard
  rcases finiteCartanClassification ι M hfin hind with
    ⟨n, -, h⟩ | ⟨n, hn, h⟩ | ⟨n, hn, h⟩ | ⟨n, hn, h⟩ | h | h | h | h | h
  · exact CartanData.of_hasCartanMatrix h (cartanData_A n (hcardn h))
  · rcases eq_or_lt_of_le hn with rfl | hn3
    · exact absurd ⟨2, le_rfl, hasCartanMatrix_C_two_of_B_two h⟩ hns
    · exact CartanData.of_hasCartanMatrix h (cartanData_B n hn3)
  · exact absurd ⟨n, hn, h⟩ hns
  · exact CartanData.of_hasCartanMatrix h (cartanData_D n hn)
  · exact CartanData.of_hasCartanMatrix h (cartanData_E 6 (by norm_num))
  · exact CartanData.of_hasCartanMatrix h (cartanData_E 7 (by norm_num))
  · exact CartanData.of_hasCartanMatrix h (cartanData_E 8 (by norm_num))
  · exact CartanData.of_hasCartanMatrix h cartanData_F₄
  · exact CartanData.of_hasCartanMatrix h cartanData_G₂

end Langlands.Covering.BrylinskiDeligne.MatsumotoExtension

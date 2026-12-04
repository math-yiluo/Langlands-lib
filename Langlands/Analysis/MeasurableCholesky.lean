import Langlands.Analysis.PositiveKernelHilbert
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Measurable realization of fields of positive semidefinite kernels in `ℓ²(ℕ)`

For any complex kernel `K : ℕ → ℕ → ℂ`, `L n k = choleskyColumn K k n` is the coefficient in
row `n` and column `k` defined by the explicit recursion

`L n k = (K k n - ∑_{j < k} conj (L k j) * L n j) / √(Re (K k k) - ∑_{j < k} ‖L k j‖²)`,

with division by zero giving zero. For vectors `v n` of an inner product space with
`K i j = ⟪v i, v j⟫`, the entry `L n k` is the coefficient `⟪ê k, v n⟫` of `v n` along the
`k`-th normalized Gram–Schmidt vector (`choleskyColumn_eq_inner`). Hence for every positive
semidefinite kernel (`PositiveKernel ℕ`) the coefficients form a lower-triangular factor (the
Cholesky factor), and `K i j = ∑_k conj (L i k) * L j k`, that is `K = conj(L) Lᵀ` for the
row-indexed matrix `L`.

The truncated rows `choleskyVector K n = ∑_{k ≤ n} L n k • δ_k` are finitely supported vectors
of `ℓ²(ℕ)`; for a positive semidefinite kernel they are the whole rows of `L`, and
`⟪choleskyVector K i, choleskyVector K j⟫ = K i j`. The entries are built from those of `K` by
finitely many measurable operations, so a measurable field `z ↦ K z` of positive semidefinite
kernels is realized by strongly measurable fields of vectors in the fixed Hilbert
space `ℓ²(ℕ)` (`exists_stronglyMeasurable_lp_inner_eq`).
-/

noncomputable section

open scoped BigOperators ComplexConjugate
open Finset InnerProductSpace MeasureTheory

set_option autoImplicit false

namespace Langlands.Analysis

/-- For any complex kernel `K` on `ℕ`, `L n k = choleskyColumn K k n` is the recursively defined
coefficient in row `n` and column `k`:
`(K k n - ∑_{j < k} conj (L k j) * L n j) / √(Re (K k k) - ∑_{j < k} ‖L k j‖²)`, with division
by zero giving zero. For a positive semidefinite kernel these coefficients form a
lower-triangular factor (`choleskyColumn_eq_zero_of_lt`, `eq_sum_choleskyColumn`). -/
def choleskyColumn (K : ℕ → ℕ → ℂ) (k : ℕ) (n : ℕ) : ℂ :=
  (K k n - ∑ j : Fin k, conj (choleskyColumn K j k) * choleskyColumn K j n) /
    ((Real.sqrt ((K k k).re - ∑ j : Fin k, ‖choleskyColumn K j k‖ ^ 2) : ℝ) : ℂ)
termination_by k
decreasing_by all_goals exact j.isLt

/-- The defining recursion of `choleskyColumn`, with sums over `range k`. -/
theorem choleskyColumn_eq (K : ℕ → ℕ → ℂ) (k n : ℕ) :
    choleskyColumn K k n =
      (K k n - ∑ j ∈ range k, conj (choleskyColumn K j k) * choleskyColumn K j n) /
        ((Real.sqrt ((K k k).re - ∑ j ∈ range k, ‖choleskyColumn K j k‖ ^ 2) : ℝ) : ℂ) := by
  rw [choleskyColumn,
    Fin.sum_univ_eq_sum_range (fun j => conj (choleskyColumn K j k) * choleskyColumn K j n),
    Fin.sum_univ_eq_sum_range (fun j => ‖choleskyColumn K j k‖ ^ 2)]

section GramSchmidt

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (v : ℕ → E)

local notation "⟪" x ", " y "⟫" => inner ℂ x y

private theorem rclike_ofReal_eq (x : ℝ) : (RCLike.ofReal x : ℂ) = (x : ℂ) := rfl

private theorem gramSchmidt_term (i n : ℕ) :
    (⟪gramSchmidt ℂ v i, v n⟫ / (‖gramSchmidt ℂ v i‖ : ℂ) ^ 2) • gramSchmidt ℂ v i =
      ⟪gramSchmidtNormed ℂ v i, v n⟫ • gramSchmidtNormed ℂ v i := by
  rw [gramSchmidtNormed, inner_smul_left, smul_smul]
  congr 1
  simp only [map_inv₀, rclike_ofReal_eq, Complex.conj_ofReal]
  ring

private theorem inner_gramSchmidt_self (n : ℕ) :
    ⟪gramSchmidt ℂ v n, v n⟫ = (‖gramSchmidt ℂ v n‖ : ℂ) ^ 2 := by
  conv_lhs => rw [gramSchmidt_def'' ℂ v n]
  rw [inner_add_right, inner_sum, inner_self_eq_norm_sq_to_K, rclike_ofReal_eq]
  refine (congrArg (fun x => (‖gramSchmidt ℂ v n‖ : ℂ) ^ 2 + x)
    (Finset.sum_eq_zero fun i hi => ?_)).trans (add_zero _)
  rw [inner_smul_right, gramSchmidt_orthogonal ℂ v (Finset.mem_Iio.1 hi).ne', mul_zero]

private theorem gramSchmidt_eq_smul (n : ℕ) :
    gramSchmidt ℂ v n = ⟪gramSchmidtNormed ℂ v n, v n⟫ • gramSchmidtNormed ℂ v n := by
  rw [← gramSchmidt_term, inner_gramSchmidt_self]
  by_cases h : gramSchmidt ℂ v n = 0
  · simp [h]
  · rw [div_self (pow_ne_zero 2 (by exact_mod_cast norm_ne_zero_iff.2 h)), one_smul]

/-- Each vector is the sum of its components along the normalized Gram–Schmidt vectors of index
at most its own. -/
theorem eq_sum_inner_gramSchmidtNormed_smul (n : ℕ) :
    v n = ∑ k ∈ range (n + 1), ⟪gramSchmidtNormed ℂ v k, v n⟫ • gramSchmidtNormed ℂ v k := by
  rw [sum_range_succ, ← gramSchmidt_eq_smul]
  conv_lhs => rw [gramSchmidt_def'' ℂ v n]
  rw [add_comm, Nat.Iio_eq_range]
  exact congrArg (· + gramSchmidt ℂ v n) (sum_congr rfl fun i _ => gramSchmidt_term v i n)

/-- The component of `v n` along a later normalized Gram–Schmidt vector vanishes. -/
theorem inner_gramSchmidtNormed_eq_zero_of_lt {k n : ℕ} (h : n < k) :
    ⟪gramSchmidtNormed ℂ v k, v n⟫ = 0 := by
  rw [gramSchmidtNormed, inner_smul_left, gramSchmidt_inv_triangular ℂ v h, mul_zero]

/-- Let `C` be the matrix whose column `n` contains the normalized Gram–Schmidt coordinates
`C k n = ⟪ê k, v n⟫` of `v n`. Then the Gram matrix of the `v n` is `Cᴴ C`, entrywise as
follows. -/
theorem inner_eq_sum_inner_gramSchmidtNormed (i j N : ℕ) (hj : j < N) :
    ⟪v i, v j⟫ =
      ∑ k ∈ range N, conj ⟪gramSchmidtNormed ℂ v k, v i⟫ * ⟪gramSchmidtNormed ℂ v k, v j⟫ := by
  have hexp : v j = ∑ k ∈ range N, ⟪gramSchmidtNormed ℂ v k, v j⟫ • gramSchmidtNormed ℂ v k := by
    rw [← sum_subset (range_subset_range.2 (Nat.succ_le_of_lt hj)) fun k _ hk => ?_]
    · exact eq_sum_inner_gramSchmidtNormed_smul v j
    · rw [inner_gramSchmidtNormed_eq_zero_of_lt v (by simpa using hk), zero_smul]
  conv_lhs => rw [hexp]
  rw [inner_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [inner_smul_right, ← inner_conj_symm (v i) (gramSchmidtNormed ℂ v k), mul_comm]

/-- The normalized Gram–Schmidt coefficients satisfy the Cholesky recursion. -/
theorem inner_gramSchmidtNormed_eq (k n : ℕ) :
    ⟪gramSchmidtNormed ℂ v k, v n⟫ =
      (⟪v k, v n⟫ - ∑ j ∈ range k,
          conj ⟪gramSchmidtNormed ℂ v j, v k⟫ * ⟪gramSchmidtNormed ℂ v j, v n⟫) /
        ((Real.sqrt ((⟪v k, v k⟫).re -
          ∑ j ∈ range k, ‖⟪gramSchmidtNormed ℂ v j, v k⟫‖ ^ 2) : ℝ) : ℂ) := by
  set g := gramSchmidt ℂ v k with hg_def
  have hg : g = v k - ∑ j ∈ range k, ⟪gramSchmidtNormed ℂ v j, v k⟫ • gramSchmidtNormed ℂ v j := by
    have h := eq_sum_inner_gramSchmidtNormed_smul v k
    rw [sum_range_succ, ← gramSchmidt_eq_smul] at h
    rw [eq_sub_iff_add_eq, add_comm]
    exact h.symm
  have hinner (n : ℕ) : ⟪g, v n⟫ = ⟪v k, v n⟫ - ∑ j ∈ range k,
      conj ⟪gramSchmidtNormed ℂ v j, v k⟫ * ⟪gramSchmidtNormed ℂ v j, v n⟫ := by
    rw [hg, inner_sub_left, sum_inner]
    simp only [inner_smul_left]
  have hsq : ‖g‖ ^ 2 = (⟪v k, v k⟫).re -
      ∑ j ∈ range k, ‖⟪gramSchmidtNormed ℂ v j, v k⟫‖ ^ 2 := by
    have h := congrArg Complex.re (inner_gramSchmidt_self v k)
    rw [← hg_def, hinner k, Complex.sub_re, Complex.re_sum] at h
    simp only [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re] at h
    exact h.symm
  have hnorm : ‖g‖ = Real.sqrt ((⟪v k, v k⟫).re -
      ∑ j ∈ range k, ‖⟪gramSchmidtNormed ℂ v j, v k⟫‖ ^ 2) := by
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  rw [← hnorm, ← hinner n, gramSchmidtNormed, inner_smul_left, ← hg_def]
  simp only [map_inv₀, RCLike.conj_ofReal]
  rw [div_eq_inv_mul]
  rfl

/-- For vectors with Gram matrix `K`, `choleskyColumn K k n` is the coefficient of `v n` along
the `k`-th normalized Gram–Schmidt vector. -/
theorem choleskyColumn_eq_inner (K : ℕ → ℕ → ℂ) (hK : ∀ i j, K i j = ⟪v i, v j⟫) (k : ℕ) :
    ∀ n, choleskyColumn K k n = ⟪gramSchmidtNormed ℂ v k, v n⟫ := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro n
    have hs1 : ∑ j ∈ range k, conj (choleskyColumn K j k) * choleskyColumn K j n =
        ∑ j ∈ range k, conj ⟪gramSchmidtNormed ℂ v j, v k⟫ * ⟪gramSchmidtNormed ℂ v j, v n⟫ :=
      sum_congr rfl fun j hj => by rw [ih j (mem_range.1 hj) k, ih j (mem_range.1 hj) n]
    have hs2 : ∑ j ∈ range k, ‖choleskyColumn K j k‖ ^ 2 =
        ∑ j ∈ range k, ‖⟪gramSchmidtNormed ℂ v j, v k⟫‖ ^ 2 :=
      sum_congr rfl fun j hj => by rw [ih j (mem_range.1 hj) k]
    rw [choleskyColumn_eq, hs1, hs2, hK, hK, inner_gramSchmidtNormed_eq]

end GramSchmidt

section PositiveKernel

variable (K : PositiveKernel ℕ)

/-- The Cholesky factor of a positive semidefinite kernel is lower triangular. -/
theorem choleskyColumn_eq_zero_of_lt {k n : ℕ} (h : n < k) : choleskyColumn K k n = 0 := by
  rw [choleskyColumn_eq_inner K.vec K (fun i j => (K.inner_vec_vec i j).symm),
    inner_gramSchmidtNormed_eq_zero_of_lt K.vec h]

/-- **Cholesky factorization.** For `K : PositiveKernel ℕ`, the row-indexed matrix
`L n k = choleskyColumn K k n` satisfies `K = conj(L) Lᵀ`, entrywise
`K i j = ∑_{k < N} conj (L i k) * L j k` whenever `j < N`. -/
theorem eq_sum_choleskyColumn (i j N : ℕ) (hj : j < N) :
    K i j = ∑ k ∈ range N, conj (choleskyColumn K k i) * choleskyColumn K k j := by
  have hK : ∀ i j, K i j = inner ℂ (K.vec i) (K.vec j) := fun i j => (K.inner_vec_vec i j).symm
  rw [hK, inner_eq_sum_inner_gramSchmidtNormed K.vec i j N hj]
  refine sum_congr rfl fun k _ => ?_
  rw [choleskyColumn_eq_inner K.vec K hK, choleskyColumn_eq_inner K.vec K hK]

end PositiveKernel

/-- The truncation to `k ≤ n` of row `n` of the coefficients `L n k = choleskyColumn K k n`, as a
finitely supported vector of `ℓ²(ℕ)`. For a positive semidefinite kernel `L n k = 0` for `k > n`,
so this is the whole row (`choleskyVector_eq_sum`). -/
def choleskyVector (K : ℕ → ℕ → ℂ) (n : ℕ) : lp (fun _ : ℕ => ℂ) 2 :=
  ∑ k ∈ range (n + 1), lp.single 2 k (choleskyColumn K k n)

private theorem inner_sum_single (s : Finset ℕ) (a b : ℕ → ℂ) :
    inner ℂ (∑ k ∈ s, lp.single 2 k (a k) : lp (fun _ : ℕ => ℂ) 2)
        (∑ l ∈ s, lp.single 2 l (b l)) = ∑ k ∈ s, conj (a k) * b k := by
  rw [sum_inner]
  refine sum_congr rfl fun k hk => ?_
  rw [lp.inner_single_left, RCLike.inner_apply', lp.coeFn_sum, Finset.sum_apply]
  simp only [lp.coeFn_single, Finset.sum_pi_single, hk, ↓reduceIte]

/-- For a positive semidefinite kernel, the row vector is the sum over any range containing its
support. -/
theorem choleskyVector_eq_sum (K : PositiveKernel ℕ) (n N : ℕ) (hn : n < N) :
    choleskyVector K n = ∑ k ∈ range N, lp.single 2 k (choleskyColumn K k n) := by
  refine sum_subset (range_subset_range.2 (Nat.succ_le_of_lt hn)) fun k _ hk => ?_
  rw [choleskyColumn_eq_zero_of_lt K (by simpa using hk), lp.single_zero]

/-- **Realization in `ℓ²(ℕ)`.** The Cholesky rows of a positive semidefinite kernel have the
kernel as Gram matrix. -/
theorem inner_choleskyVector (K : PositiveKernel ℕ) (i j : ℕ) :
    inner ℂ (choleskyVector K i) (choleskyVector K j) = K i j := by
  rw [choleskyVector_eq_sum K i (i + j + 1) (by omega),
    choleskyVector_eq_sum K j (i + j + 1) (by omega), inner_sum_single,
    eq_sum_choleskyColumn K i j (i + j + 1) (by omega)]

section Measurable

variable {Z : Type*} [MeasurableSpace Z]

/-- The Cholesky entries of a measurable field of kernels are measurable. -/
theorem measurable_choleskyColumn (K : Z → ℕ → ℕ → ℂ)
    (hK : ∀ i j, Measurable fun z => K z i j) (k : ℕ) :
    ∀ n, Measurable fun z => choleskyColumn (K z) k n := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro n
    refine (congrArg Measurable (funext fun z => choleskyColumn_eq (K z) k n)).mpr ?_
    have hconj := Complex.continuous_conj.measurable
    refine Measurable.div ((hK k n).sub (Finset.measurable_sum _ fun j hj =>
      (hconj.comp (ih j (mem_range.1 hj) k)).mul (ih j (mem_range.1 hj) n))) ?_
    refine Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp ?_)
    exact (Complex.continuous_re.measurable.comp (hK k k)).sub
      (Finset.measurable_sum _ fun j hj => ((ih j (mem_range.1 hj) k).norm).pow_const 2)

/-- The Cholesky rows of a measurable field of kernels are strongly measurable. -/
theorem stronglyMeasurable_choleskyVector (K : Z → ℕ → ℕ → ℂ)
    (hK : ∀ i j, Measurable fun z => K z i j) (n : ℕ) :
    StronglyMeasurable fun z => choleskyVector (K z) n := by
  simp only [choleskyVector]
  refine Finset.stronglyMeasurable_fun_sum _ fun k _ => ?_
  have h : (fun z => (lp.single 2 k (choleskyColumn (K z) k n) : lp (fun _ : ℕ => ℂ) 2)) =
      fun z => choleskyColumn (K z) k n • (lp.single 2 k 1 : lp (fun _ : ℕ => ℂ) 2) := by
    funext z
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  rw [h]
  exact (measurable_choleskyColumn K hK k n).stronglyMeasurable.smul_const _

/-- **Measurable fields of positive semidefinite kernels on `ℕ`.** A measurable field of
positive semidefinite kernels is the Gram matrix field of strongly measurable fields of vectors
of `ℓ²(ℕ)`. -/
theorem exists_stronglyMeasurable_lp_inner_eq (K : Z → PositiveKernel ℕ)
    (hK : ∀ i j, Measurable fun z => K z i j) :
    ∃ e : Z → ℕ → lp (fun _ : ℕ => ℂ) 2,
      (∀ n, StronglyMeasurable fun z => e z n) ∧ ∀ z i j, inner ℂ (e z i) (e z j) = K z i j :=
  ⟨fun z => choleskyVector (K z), stronglyMeasurable_choleskyVector (fun z => K z) hK,
    fun z i j => inner_choleskyVector (K z) i j⟩

end Measurable

end Langlands.Analysis

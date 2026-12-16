import Langlands.Covering.KazhdanPatterson.KPArchPowerJacobian

/-! # Spectral coordinates for adjoining a complex column -/

noncomputable section
set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPArchRadial
open Finset Matrix
open scoped ComplexOrder ComplexConjugate

variable {m k : ℕ}

/-- The Gram matrix in an eigenbasis of the previous block, extended by a zero row
and column, after the addition of one more column. -/
def gramUpdate (d : Fin m → ℝ) (z : Fin m → ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  diagonal (fun i => (d i : ℂ)) + vecMulVec z (star z)

theorem gramUpdate_posSemidef {d : Fin m → ℝ} (hd : ∀ i, 0 ≤ d i) (z : Fin m → ℂ) :
    (gramUpdate d z).PosSemidef :=
  (PosSemidef.diagonal (fun i => Complex.zero_le_real.mpr (hd i))).add
    (posSemidef_vecMulVec_self_star z)

private theorem det_diagonal_sub_column (b z : Fin m → ℂ) (i : Fin m) (hb : b i = 0)
    (hz : z i ≠ 0) :
    (diagonal b - vecMulVec z (star z)).det =
      -(z i * conj (z i)) * ∏ j ∈ univ.erase i, b j := by
  let v := fun j => -(z i * conj (z j))
  let c := Function.update b i 1
  let B : Matrix (Fin m) (Fin m) ℂ := (1 : Matrix (Fin m) (Fin m) ℂ).updateRow i v
  have hB : B.det = v i := by
    have hv : v = ∑ j, v j • (1 : Matrix (Fin m) (Fin m) ℂ) j := by
      ext j
      simp [Finset.sum_apply, Matrix.one_apply]
    unfold B
    conv_lhs => rw [hv]
    rw [det_updateRow_sum, det_one, smul_eq_mul, mul_one]
  have hrow (j) : (diagonal c * B) i j = v j := by
    simp [diagonal_mul, B, c]
  have he : (diagonal b - vecMulVec z (star z)).det = (diagonal c * B).det := by
    apply det_eq_of_forall_row_eq_smul_add_const (fun l => if l = i then 0 else z l / z i) i
      (by simp)
    intro l j
    rw [hrow, Matrix.sub_apply, vecMulVec_apply, Pi.star_apply, Complex.star_def]
    by_cases hl : l = i
    · subst l
      simp [hrow, diagonal_apply, hb, v]
    · rw [diagonal_mul, show c l = b l from Function.update_of_ne hl _ _,
        show B l j = (1 : Matrix (Fin m) (Fin m) ℂ) l j by simp [B, hl],
        ite_eq_right hl, diagonal_apply, one_apply]
      unfold v
      split <;> field_simp <;> ring
  rw [he, det_mul, hB, det_diagonal, ← mul_prod_erase _ _ (mem_univ i),
    show c i = 1 by simp [c], one_mul, mul_comm]
  exact congrArg (v i * ·) (prod_congr rfl fun j hj => Function.update_of_ne (mem_erase.mp hj).1 _ _)

/-- At an old eigenvalue, elementary row operations isolate just one squared modulus. -/
theorem gramUpdate_eval (d : Fin m → ℝ) (z : Fin m → ℂ) (i : Fin m) (hz : z i ≠ 0) :
    (gramUpdate d z).charpoly.eval (d i : ℂ) =
      ((-Complex.normSq (z i) * nodeFactor d i : ℝ) : ℂ) := by
  rw [eval_charpoly, gramUpdate, ← sub_sub, scalar_apply, diagonal_sub,
    det_diagonal_sub_column _ z i (by simp) hz]
  simp [nodeFactor, Complex.mul_conj]

private theorem eigenvalue_ne {d : Fin m → ℝ} {z : Fin m → ℂ}
    (h : (gramUpdate d z).IsHermitian) (hd : Function.Injective d) (hz : ∀ i, z i ≠ 0)
    (i j : Fin m) : h.eigenvalues j ≠ d i := by
  intro he
  have hn := gramUpdate_eval d z i (hz i)
  rw [h.charpoly_eq, Polynomial.eval_prod, prod_eq_zero (mem_univ j) (by simp [he])] at hn
  exact (mul_ne_zero (neg_ne_zero.mpr (Complex.normSq_pos.mpr (hz i)).ne')
    (nodeFactor_ne_zero hd i)) (Complex.ofReal_injective (hn.symm.trans Complex.ofReal_zero.symm))

/-- When the diagonal has distinct entries and the added column is nowhere zero,
each eigenspace of the new matrix is one dimensional. -/
theorem gramUpdate_injective {d : Fin m → ℝ} {z : Fin m → ℂ}
    (h : (gramUpdate d z).IsHermitian) (hd : Function.Injective d) (hz : ∀ i, z i ≠ 0) :
    Function.Injective h.eigenvalues := by
  let v := fun j => (⇑(h.eigenvectorBasis j) : Fin m → ℂ)
  let c := fun j => star z ⬝ᵥ v j
  let w := fun (u : ℝ) i => z i / ((u : ℂ) - d i)
  have hv (j) : v j = c j • w (h.eigenvalues j) := by
    ext i
    have he := congrFun (h.mulVec_eigenvectorBasis j) i
    change ((diagonal (fun l => (d l : ℂ)) + vecMulVec z (star z)) *ᵥ v j) i =
      ((h.eigenvalues j) • v j) i at he
    rw [Matrix.add_mulVec, Pi.add_apply, mulVec_diagonal, vecMulVec_mulVec,
      Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
      Pi.smul_apply, RCLike.real_smul_eq_coe_smul (K := ℂ)] at he
    change (d i : ℂ) * v j i + z i * c j = (h.eigenvalues j : ℂ) * v j i at he
    have hn := sub_ne_zero.mpr (Complex.ofReal_injective.ne (eigenvalue_ne h hd hz i j))
    unfold w
    rw [Pi.smul_apply, smul_eq_mul, ← mul_div_assoc, eq_div_iff hn]
    linear_combination -he
  let U := star (h.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)
  have hu (j) : c j • (U *ᵥ w (h.eigenvalues j)) = Pi.single j (1 : ℂ) := by
    rw [← Matrix.mulVec_smul, ← hv]
    exact h.star_eigenvectorUnitary_mulVec j
  have hc (j) : c j ≠ 0 := by
    intro hc
    simpa [hc] using congrFun (hu j) j
  intro i j hij
  by_contra hne
  have he := congrFun (hu i) i
  rw [hij, Pi.single_eq_same, Pi.smul_apply, smul_eq_mul] at he
  have hf := congrFun (hu j) i
  rw [Pi.single_eq_of_ne hne, Pi.smul_apply, smul_eq_mul] at hf
  rw [(mul_eq_zero.mp hf).resolve_left (hc j), mul_zero] at he
  exact zero_ne_one he

/-- Real eigenvalues in increasing order, with multiplicity. -/
def orderedSpectrum {A : Matrix (Fin m) (Fin m) ℂ} (h : A.IsHermitian) : Fin m → ℝ :=
  h.eigenvalues ∘ Tuple.sort h.eigenvalues

theorem gramUpdate_nodal {d : Fin m → ℝ} {z : Fin m → ℂ}
    (h : (gramUpdate d z).IsHermitian) (i : Fin m) (hz : z i ≠ 0) :
    (∏ j, (d i - orderedSpectrum h j)) = -Complex.normSq (z i) * nodeFactor d i := by
  have he := gramUpdate_eval d z i hz
  rw [h.charpoly_eq, Polynomial.eval_prod] at he
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at he
  have hp := Equiv.prod_comp (Tuple.sort h.eigenvalues) (fun j => d i - h.eigenvalues j)
  refine hp.trans (Complex.ofReal_injective ?_)
  simpa only [Complex.ofReal_prod, Complex.ofReal_sub] using! he

private theorem nodeFactor_ite (d : Fin m → ℝ) (i : Fin m) :
    nodeFactor d i = ∏ j, if j = i then 1 else d i - d j := by
  rw [← mul_prod_erase _ (fun j => if j = i then 1 else d i - d j) (mem_univ i),
    ite_eq_left rfl, one_mul]
  exact prod_congr rfl fun j hj => (ite_eq_right (mem_erase.mp hj).1).symm

theorem nodeFactor_cons_zero (x : Fin k → ℝ) :
    nodeFactor (Fin.cons 0 x : Fin (k+1) → ℝ) 0 = ∏ i, -x i := by
  simp [nodeFactor_ite, Fin.prod_univ_succ]

theorem nodeFactor_cons_succ (x : Fin k → ℝ) (i : Fin k) :
    nodeFactor (Fin.cons 0 x : Fin (k+1) → ℝ) i.succ = x i * nodeFactor x i := by
  simp [nodeFactor_ite, Fin.prod_univ_succ, Ne.symm (Fin.succ_ne_zero i)]

/-- Spectral parameters on a fixed-product slice, in increasing order. Only
the region where all squared column moduli are positive is used. -/
def columnDomain (x : Fin k → ℝ) (P : ℝ) : Set (Fin k → ℝ) :=
  {y | (∀ i, 0 < withProduct P y i) ∧ StrictMono (withProduct P y) ∧
    ∀ i, 0 < columnSquares x P y i}

theorem cons_zero_injective {x : Fin k → ℝ} (hx : Function.Injective x)
    (hx0 : ∀ i, 0 < x i) : Function.Injective (Fin.cons 0 x : Fin (k+1) → ℝ) :=
  Fin.cons_injective_of_injective (by rintro ⟨i, hi⟩; exact (hx0 i).ne' hi) hx

theorem cons_zero_nonneg {x : Fin k → ℝ} (hx0 : ∀ i, 0 < x i) :
    ∀ j, 0 ≤ (Fin.cons 0 x : Fin (k+1) → ℝ) j := by
  intro j
  cases j using Fin.cases
  · simp
  · simpa using (hx0 _).le

theorem withProduct_prod {y : Fin k → ℝ} (hy : ∀ i, 0 < y i) (P : ℝ) :
    (∏ j, withProduct P y j) = P := by
  rw [Fin.prod_univ_succ]
  simp only [withProduct_zero, withProduct_succ]
  exact div_mul_cancel₀ _ (prod_ne_zero_iff.mpr fun i _ => (hy i).ne')

theorem columnSquares_eval {x : Fin k → ℝ} (hx : Function.Injective x)
    (hx0 : ∀ i, 0 < x i) (P : ℝ) (y : Fin k → ℝ) (i : Fin k) :
    (∏ j, (x i - withProduct P y j)) =
      -columnSquares x P y i * (x i * nodeFactor x i) := by
  have h₁ := (hx0 i).ne'
  have h₂ := nodeFactor_ne_zero hx i
  rw [Fin.prod_univ_succ, columnSquares]
  simp only [withProduct_succ]
  field_simp

/-- The ordered spectrum of a column update gives parameters in the positive
domain and recovers the squared moduli of the column. -/
theorem gramUpdate_coordinates {x : Fin k → ℝ} {z : Fin (k+1) → ℂ} {P : ℝ}
    (hx : Function.Injective x) (hx0 : ∀ i, 0 < x i) (hz : ∀ j, z j ≠ 0)
    (hp : P = Complex.normSq (z 0) * ∏ i, x i)
    (h : (gramUpdate (Fin.cons 0 x) z).IsHermitian) :
    ∃ y ∈ columnDomain x P, withProduct P y = orderedSpectrum h ∧
      columnSquares x P y = fun i => Complex.normSq (z i.succ) := by
  have hd := cons_zero_injective hx hx0
  have hm : StrictMono (orderedSpectrum h) :=
    (Tuple.monotone_sort h.eigenvalues).strictMono_of_injective
      ((gramUpdate_injective h hd hz).comp (Tuple.sort h.eigenvalues).injective)
  have hpos (j) : 0 < orderedSpectrum h j := by
    have hne := eigenvalue_ne h hd hz 0 (Tuple.sort h.eigenvalues j)
    rw [Fin.cons_zero] at hne
    exact lt_of_le_of_ne
      ((gramUpdate_posSemidef (cons_zero_nonneg hx0) z).eigenvalues_nonneg _) hne.symm
  have hprod : (∏ j, orderedSpectrum h j) = P := by
    have he := gramUpdate_nodal h 0 (hz 0)
    rw [Fin.cons_zero, nodeFactor_cons_zero] at he
    simp only [zero_sub, prod_neg, card_univ, Fintype.card_fin, pow_succ] at he
    rw [hp]
    apply mul_left_cancel₀ (show (-1 : ℝ) ^ k ≠ 0 by positivity)
    linear_combination -he
  let y : Fin k → ℝ := fun i => orderedSpectrum h i.succ
  have hw : withProduct P y = orderedSpectrum h := by
    ext j
    cases j using Fin.cases
    · rw [withProduct_zero, div_eq_iff (prod_ne_zero_iff.mpr fun i _ => (hpos i.succ).ne')]
      exact hprod.symm.trans (Fin.prod_univ_succ _)
    · rw [withProduct_succ]
  have he : columnSquares x P y = fun i => Complex.normSq (z i.succ) := by
    ext i
    have hc := columnSquares_eval hx hx0 P y i
    have hg := gramUpdate_nodal h i.succ (hz i.succ)
    rw [hw] at hc
    rw [Fin.cons_succ, nodeFactor_cons_succ] at hg
    exact neg_injective (mul_right_cancel₀ (mul_ne_zero (hx0 i).ne'
      (nodeFactor_ne_zero hx i)) (hc.symm.trans hg))
  refine ⟨y, ?_, hw, he⟩
  unfold columnDomain
  simp only [Set.mem_ofPred_eq, he, hw]
  exact ⟨hpos, hm, fun i => Complex.normSq_pos.mpr (hz _)⟩

theorem columnDomain_pos {x y : Fin k → ℝ} {P : ℝ} (hy : y ∈ columnDomain x P) :
    ∀ j, 0 < y j := fun j => by simpa using hy.1 j.succ

theorem columnDomain_injective {x y : Fin k → ℝ} {P : ℝ} (hy : y ∈ columnDomain x P) :
    Function.Injective y := by
  intro i j hij
  exact Fin.succ_injective _ (hy.2.1.injective (by simpa using hij))

private theorem sort_roots_nodal {u : Fin m → ℝ} (hu : Monotone u) :
    (Lagrange.nodal univ u).roots.sort (· ≤ ·) = List.ofFn u := by
  have hr : (Lagrange.nodal univ u).roots = univ.val.map u := by
    rw [Lagrange.nodal, Polynomial.roots_prod]
    · simp
    · exact Lagrange.nodal_ne_zero
  rw [hr, Fin.univ_val_map, Multiset.coe_sort]
  apply List.mergeSort_of_pairwise
  simp_rw [decide_eq_true_eq, ← List.sortedLE_iff_pairwise]
  exact hu.sortedLE_ofFn

/-- Equality of the squared moduli determines the entire ordered spectrum. The
missing evaluation at zero is supplied by the common product. -/
theorem columnSquares_injOn {x : Fin k → ℝ} (hx : Function.Injective x)
    (hx0 : ∀ i, 0 < x i) (P : ℝ) : Set.InjOn (columnSquares x P) (columnDomain x P) := by
  intro y hy w hw he
  have hp : Lagrange.nodal univ (withProduct P y) = Lagrange.nodal univ (withProduct P w) := by
    apply Polynomial.eq_of_degree_le_of_eval_index_eq univ
      (cons_zero_injective hx hx0).injOn
    · rw [Lagrange.degree_nodal]
    · rw [Lagrange.degree_nodal, Lagrange.degree_nodal]
    · rw [Lagrange.nodal_monic.leadingCoeff, Lagrange.nodal_monic.leadingCoeff]
    intro i _
    rw [Lagrange.eval_nodal, Lagrange.eval_nodal]
    cases i using Fin.cases
    · simp only [Fin.cons_zero, zero_sub, prod_neg, withProduct_prod (columnDomain_pos hy),
        withProduct_prod (columnDomain_pos hw)]
    · rw [Fin.cons_succ, columnSquares_eval hx hx0, columnSquares_eval hx hx0, he]
  have hu : withProduct P y = withProduct P w := by
    rw [← List.ofFn_inj, ← sort_roots_nodal hy.2.1.monotone,
      ← sort_roots_nodal hw.2.1.monotone, hp]
  ext i
  simpa using congrFun hu i.succ

/-- The fixed-product coordinates parametrize the full positive orthant of
squared moduli for each simple positive old spectrum. -/
theorem columnSquares_bijOn {x : Fin k → ℝ} {P : ℝ} (hx : Function.Injective x)
    (hx0 : ∀ i, 0 < x i) (hp : 0 < P) :
    Set.BijOn (columnSquares x P) (columnDomain x P) {t | ∀ i, 0 < t i} := by
  refine ⟨fun _ hy => hy.2.2, columnSquares_injOn hx hx0 P, ?_⟩
  intro t ht
  change ∀ i, 0 < t i at ht
  have hX : 0 < ∏ i, x i := prod_pos fun _ _ => hx0 _
  let u : Fin (k+1) → ℝ := Fin.cons (P / ∏ i, x i) t
  have hu (j) : 0 < u j := by
    cases j using Fin.cases
    · simpa [u] using div_pos hp hX
    · simpa [u] using ht _
  let z := fun j => (Real.sqrt (u j) : ℂ)
  have he (j) : Complex.normSq (z j) = u j := by
    unfold z
    rw [Complex.normSq_ofReal, Real.mul_self_sqrt (hu j).le]
  have hz (j) : z j ≠ 0 := Complex.normSq_pos.mp ((he j).symm ▸ hu j)
  have hprod : P = Complex.normSq (z 0) * ∏ i, x i := by
    rw [he, show u 0 = P / ∏ i, x i from Fin.cons_zero .., div_mul_cancel₀ _ hX.ne']
  obtain ⟨y, hy, _, hy'⟩ := gramUpdate_coordinates hx hx0 hz hprod
    (gramUpdate_posSemidef (cons_zero_nonneg hx0) z).isHermitian
  exact ⟨y, hy, by ext i; simp [hy', he, u]⟩

theorem gramUpdate_orderedSpectrum {x y : Fin k → ℝ} {z : Fin (k+1) → ℂ} {P : ℝ}
    (hx : Function.Injective x) (hx0 : ∀ i, 0 < x i) (hz : ∀ j, z j ≠ 0)
    (hp : P = Complex.normSq (z 0) * ∏ i, x i)
    (h : (gramUpdate (Fin.cons 0 x) z).IsHermitian) (hy : y ∈ columnDomain x P)
    (ht : columnSquares x P y = fun i => Complex.normSq (z i.succ)) :
    orderedSpectrum h = withProduct P y := by
  obtain ⟨w, hw, hw', ht'⟩ := gramUpdate_coordinates hx hx0 hz hp h
  rw [← hw', columnSquares_injOn hx hx0 P hw hy (ht'.trans ht.symm)]

end Langlands.KazhdanPatterson.KPArchRadial

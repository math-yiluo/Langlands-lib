import Langlands.Representation.Archimedean.SpecialLinearFischerModel
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Leading minors as highest weight vectors

On `ℂ[x_{jk}]`, with `𝔤𝔩_n(ℂ)` acting by the derivations `D_X` of
`Langlands.Archimedean.SpecialLinearFischer.der`, the leading principal minors
`Δ_k = det (x_{ab})_{a, b < k}` are annihilated by every `D_{E_ij}` with `i < j`, and
`D_{E_ii} Δ_k = Δ_k` or `0` according as `i < k` or not. Hence the products
`w_a = ∏_m Δ_{m+1}^{a_m}` are highest weight vectors.
-/

noncomputable section

open MvPolynomial

set_option autoImplicit false

namespace Langlands.Archimedean.SpecialLinearFischer

variable {n : ℕ}

/-- Leibniz rule for a finite product. -/
theorem derivation_prod {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A] [DecidableEq ι]
    (D : Derivation R A A) (s : Finset ι) (f : ι → A) :
    D (∏ i ∈ s, f i) = ∑ c ∈ s, (∏ i ∈ s.erase c, f i) * D (f c) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, ih, Finset.sum_insert ha, Finset.erase_insert ha,
      smul_eq_mul, smul_eq_mul, Finset.mul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun c hc => ?_
    have hac : a ≠ c := fun h => ha (h ▸ hc)
    rw [Finset.erase_insert_of_ne hac, Finset.prod_insert fun h => ha (Finset.mem_of_mem_erase h),
      mul_assoc]

/-- A derivation of a determinant is the sum of the determinants obtained by differentiating
one column at a time. -/
theorem derivation_det {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (D : Derivation R A A) {k : ℕ} (M : Matrix (Fin k) (Fin k) A) :
    D M.det = ∑ c, (M.updateCol c fun a => D (M a c)).det := by
  simp only [Matrix.det_apply, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, map_zsmul, derivation_prod, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Units.smul_def]
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ
    (fun i => (M.updateCol c fun a => D (M a c)) (σ i) i) (Finset.mem_univ c)]
  simp only [Matrix.updateCol_self]
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  exact (Matrix.updateCol_ne (Finset.ne_of_mem_erase hi)).symm

theorem der_single_X (i j : Fin n) (v : Fin n × Fin n) :
    der (Matrix.single i j 1) (MvPolynomial.X v) =
      if v.1 = j then (MvPolynomial.X (i, v.2) : Poly n) else 0 := by
  rw [der_X]
  rw [Finset.sum_eq_single i]
  · by_cases h : v.1 = j
    · simp [h]
    · simp [h, Ne.symm h]
  · intro l _ hl
    simp [Ne.symm hl]
  · simp

/-- The matrix `(x_{b a})_{a, b < k}`, the transpose of the leading `k × k` block of the matrix
of variables. -/
def minorMatrix (k : ℕ) (hk : k ≤ n) : Matrix (Fin k) (Fin k) (Poly n) :=
  Matrix.of fun a b => MvPolynomial.X (Fin.castLE hk b, Fin.castLE hk a)

/-- The leading principal `k × k` minor `Δ_k = det (x_{ab})_{a, b < k}` (computed as the
determinant of the transposed block `minorMatrix k hk`). -/
def leadingMinor (k : ℕ) (hk : k ≤ n) : Poly n := (minorMatrix k hk).det

/-- `D_{E_ij} Δ_k = 0` for `i < j`. -/
theorem der_single_leadingMinor_of_lt {i j : Fin n} (hij : i < j) (k : ℕ) (hk : k ≤ n) :
    der (Matrix.single i j 1) (leadingMinor k hk) = 0 := by
  rw [leadingMinor, derivation_det]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases hc : Fin.castLE hk c = j
  · have hik : i.val < k := by
      have : j.val = c.val := by rw [← hc]; rfl
      have := c.isLt
      have : i.val < j.val := hij
      omega
    let i' : Fin k := ⟨i.val, hik⟩
    have hi'c : i' ≠ c := by
      intro h
      have : j.val = c.val := by rw [← hc]; rfl
      have h2 : i.val = c.val := congrArg Fin.val h
      have : i.val < j.val := hij
      omega
    apply Matrix.det_zero_of_column_eq hi'c
    intro a
    rw [Matrix.updateCol_ne hi'c, Matrix.updateCol_self]
    simp only [minorMatrix, Matrix.of_apply, der_single_X, hc]
    rfl
  · apply Matrix.det_eq_zero_of_column_eq_zero c
    intro a
    simp [minorMatrix, der_single_X, hc]

/-- `D_{E_ii} Δ_k = Δ_k` if `i < k`, and `0` otherwise. -/
theorem der_single_self_leadingMinor (i : Fin n) (k : ℕ) (hk : k ≤ n) :
    der (Matrix.single i i 1) (leadingMinor k hk) =
      if i.val < k then leadingMinor k hk else 0 := by
  rw [leadingMinor, derivation_det]
  have key : ∀ c : Fin k, ((minorMatrix k hk).updateCol c
      fun a => der (Matrix.single i i 1) (minorMatrix k hk a c)).det =
      if c.val = i.val then (minorMatrix k hk).det else 0 := by
    intro c
    by_cases hc : c.val = i.val
    · have hc' : Fin.castLE hk c = i := Fin.ext hc
      rw [ite_eq_left hc]
      congr 1
      conv_rhs => rw [← Matrix.updateCol_eq_self (minorMatrix k hk) c]
      congr 1
      funext a
      simp [minorMatrix, der_single_X, hc']
    · have hc' : Fin.castLE hk c ≠ i := fun h => hc (congrArg Fin.val h)
      rw [ite_eq_right hc]
      apply Matrix.det_eq_zero_of_column_eq_zero c
      intro a
      simp [minorMatrix, der_single_X, hc']
  rw [Finset.sum_congr rfl fun c _ => key c]
  by_cases hi : i.val < k
  · rw [ite_eq_left hi, Finset.sum_eq_single ⟨i.val, hi⟩]
    · simp
    · intro c _ hc
      rw [ite_eq_right]
      intro h
      exact hc (Fin.ext h)
    · simp
  · rw [ite_eq_right hi]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [ite_eq_right]
    intro h
    exact hi (h ▸ c.isLt)

theorem leadingMinor_ne_zero (k : ℕ) (hk : k ≤ n) : leadingMinor k hk ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval fun v : Fin n × Fin n => if v.1 = v.2 then (1 : ℂ) else 0) h
  rw [leadingMinor, RingHom.map_det, map_zero] at this
  have h1 : (MvPolynomial.eval fun v : Fin n × Fin n => if v.1 = v.2 then (1 : ℂ) else 0).mapMatrix
      (minorMatrix k hk) = 1 := by
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, minorMatrix, Matrix.of_apply, eval_X,
      Matrix.one_apply]
    by_cases hab : a = b
    · simp [hab]
    · have : Fin.castLE hk b ≠ Fin.castLE hk a := fun h => hab (Fin.castLE_injective hk h).symm
      simp [hab, this]
  rw [h1, Matrix.det_one] at this
  exact one_ne_zero this

theorem leadingMinor_isHomogeneous (k : ℕ) (hk : k ≤ n) : (leadingMinor k hk).IsHomogeneous k := by
  rw [leadingMinor, Matrix.det_apply]
  apply IsHomogeneous.sum
  intro σ _
  rw [Units.smul_def, ← mem_homogeneousSubmodule]
  apply zsmul_mem
  rw [mem_homogeneousSubmodule]
  have := IsHomogeneous.prod Finset.univ (fun i => minorMatrix k hk (σ i) i) (fun _ => 1)
    fun i _ => isHomogeneous_X ℂ _
  simpa using this

/-- A derivation acting on an eigenvector by `e` acts on its `k`-th power by `k e`. -/
theorem derivation_pow_eigen (D : Derivation ℂ (Poly n) (Poly n)) {f : Poly n} {e : ℂ}
    (h : D f = e • f) (k : ℕ) : D (f ^ k) = ((k : ℂ) * e) • f ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Derivation.leibniz, ih, h, smul_eq_mul, smul_eq_mul,
      MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]
    push_cast
    simp only [map_mul, map_add, map_natCast, map_one]
    ring

/-- A derivation acting on each `f_i` by `e_i` acts on `∏ f_i^{a_i}` by `Σ a_i e_i`. -/
theorem derivation_prod_pow_eigen {ι : Type*} (D : Derivation ℂ (Poly n) (Poly n))
    (s : Finset ι) (f : ι → Poly n) (e : ι → ℂ) (a : ι → ℕ) (h : ∀ i ∈ s, D (f i) = e i • f i) :
    D (∏ i ∈ s, f i ^ a i) = (∑ i ∈ s, (a i : ℂ) * e i) • ∏ i ∈ s, f i ^ a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.sum_insert hb, Derivation.leibniz,
      ih fun i hi => h i (Finset.mem_insert_of_mem hi),
      derivation_pow_eigen D (h b (Finset.mem_insert_self b s)), smul_eq_mul, smul_eq_mul,
      MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul,
      map_add]
    ring

/-- The highest weight vector `w_a = ∏_m Δ_{m+1}^{a_m}`. -/
def hwPoly (a : Fin n → ℕ) : Poly n :=
  ∏ m : Fin n, leadingMinor (m.val + 1) m.isLt ^ a m

theorem der_single_hwPoly_of_lt {i j : Fin n} (hij : i < j) (a : Fin n → ℕ) :
    der (Matrix.single i j 1) (hwPoly a) = 0 := by
  rw [hwPoly, derivation_prod_pow_eigen _ _ _ (fun _ => 0) a
    fun m _ => by rw [der_single_leadingMinor_of_lt hij, zero_smul]]
  simp

theorem der_single_self_hwPoly (i : Fin n) (a : Fin n → ℕ) :
    der (Matrix.single i i 1) (hwPoly a) =
      (∑ m : Fin n, if i.val ≤ m.val then (a m : ℂ) else 0) • hwPoly a := by
  rw [hwPoly, derivation_prod_pow_eigen _ _ _ (fun m => if i.val ≤ m.val then 1 else 0) a
    fun m _ => ?_]
  · congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs <;> simp
  · rw [der_single_self_leadingMinor]
    by_cases h : i.val ≤ m.val
    · rw [ite_eq_left (Nat.lt_succ_of_le h), ite_eq_left h, one_smul]
    · rw [ite_eq_right (by omega), ite_eq_right h, zero_smul]

/-- `D_{H_m} w_a = a_m w_a` for the simple coroot `H_m = E_{mm} - E_{m+1,m+1}`. -/
theorem der_simpleCoroot_hwPoly (m : Fin n) (hm : m.val + 1 < n) (a : Fin n → ℕ) :
    der (Matrix.single m m 1 - Matrix.single ⟨m.val + 1, hm⟩ ⟨m.val + 1, hm⟩ 1) (hwPoly a) =
      (a m : ℂ) • hwPoly a := by
  rw [der_sub, Derivation.sub_apply, der_single_self_hwPoly, der_single_self_hwPoly, ← sub_smul,
    ← Finset.sum_sub_distrib]
  congr 1
  have he : (⟨m.val + 1, hm⟩ : Fin n).val = m.val + 1 := rfl
  rw [Finset.sum_eq_single m]
  · simp
  · intro l _ hl
    have : l.val ≠ m.val := fun h => hl (Fin.ext h)
    by_cases h1 : m.val ≤ l.val
    · rw [ite_eq_left h1, ite_eq_left (by omega), sub_self]
    · rw [ite_eq_right h1, ite_eq_right (by omega), sub_self]
  · simp

theorem hwPoly_ne_zero (a : Fin n → ℕ) : hwPoly a ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ (leadingMinor_ne_zero _ _)

theorem hwPoly_isHomogeneous (a : Fin n → ℕ) :
    (hwPoly a).IsHomogeneous (∑ m : Fin n, (m.val + 1) * a m) :=
  IsHomogeneous.prod _ _ _ fun _ _ => (leadingMinor_isHomogeneous _ _).pow _

end Langlands.Archimedean.SpecialLinearFischer

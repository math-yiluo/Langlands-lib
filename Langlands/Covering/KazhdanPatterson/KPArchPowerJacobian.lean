import Langlands.MathlibBase

/-! # Fixed-product spectral coordinates for a triangular complex matrix -/

noncomputable section
set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPArchRadial
open Finset Matrix

variable {k : ℕ}

/-- The derivative of the monic nodal polynomial at one of its nodes. -/
def nodeFactor (x : Fin k → ℝ) (i : Fin k) : ℝ :=
  ∏ j ∈ univ.erase i, (x i - x j)

theorem nodeFactor_ne_zero {x : Fin k → ℝ} (hx : Function.Injective x) (i : Fin k) :
    nodeFactor x i ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ hj => sub_ne_zero.mpr (hx.ne (mem_erase.mp hj).1.symm)

theorem abs_prod_nodeFactor (x : Fin k → ℝ) :
    |∏ i, nodeFactor x i| = |(vandermonde x).det| ^ 2 := by
  have he (i : Fin k) : univ.erase i = Iio i ∪ Ioi i := by
    ext j
    simp
  have hd (i : Fin k) : Disjoint (Iio i) (Ioi i) := by
    exact disjoint_left.mpr fun _ hj hj' => (mem_Iio.mp hj).asymm (mem_Ioi.mp hj')
  simp only [nodeFactor, he, prod_union (hd _), prod_mul_distrib, abs_mul, det_vandermonde,
    abs_prod, sq]
  congr 1
  · exact prod_comm' (fun i j => by simp)
  · exact prod_congr rfl fun i _ => prod_congr rfl fun j _ => abs_sub_comm _ _

private def nodalMatrix (x y : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  .of fun i j => ∏ l ∈ univ.erase j, (x i - y l)

private theorem abs_det_nodalMatrix (x y : Fin k → ℝ) (hy : Function.Injective y) :
    |(nodalMatrix x y).det| = |(vandermonde x).det| * |(vandermonde y).det| := by
  let p := fun j : Fin k => Lagrange.nodal (univ.erase j) y
  let C := Matrix.of fun (i j : Fin k) => (p j).coeff i
  have hf (z : Fin k → ℝ) : nodalMatrix z y = vandermonde z * C := by
    ext i j
    have hd : (p j).natDegree < k := by
      rw [Lagrange.natDegree_nodal, card_erase_of_mem (mem_univ j), card_univ,
        Fintype.card_fin]
      exact Nat.sub_lt (Fin.pos j) Nat.one_pos
    rw [nodalMatrix, of_apply, ← Lagrange.eval_nodal, Polynomial.eval_eq_sum_range' hd,
      ← Fin.sum_univ_eq_sum_range, Matrix.mul_apply]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have hg : nodalMatrix y y = diagonal (nodeFactor y) := by
    ext i j
    by_cases h : i = j
    · subst j
      rw [diagonal_apply_eq]
      rfl
    · rw [diagonal_apply_ne _ h, nodalMatrix, of_apply]
      exact prod_eq_zero (mem_erase.mpr ⟨h, mem_univ _⟩) (sub_self _)
  have he := congrArg (fun M => |Matrix.det M|) hg
  rw [hf, det_mul, abs_mul, det_diagonal, abs_prod_nodeFactor, sq] at he
  rw [hf, det_mul, abs_mul,
    mul_left_cancel₀ (abs_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hy)) he]

/-- Relative nodal determinant arising when the old spectrum is `x` and the free
coordinates of the new spectrum are `y`. -/
theorem abs_det_relativeNodal {x y : Fin k → ℝ} (hx : Function.Injective x)
    (hy : Function.Injective y) (v : Fin k → ℝ) :
    |(Matrix.of (fun i j => v j * (∏ l ∈ univ.erase j, (x i - y l)) / nodeFactor x i)).det| =
      |∏ j, v j| * |(vandermonde y).det| / |(vandermonde x).det| := by
  let A := nodalMatrix x y
  let B := Matrix.of fun i j => v j * A i j
  have he : Matrix.of (fun i j => v j * (∏ l ∈ univ.erase j, (x i - y l)) / nodeFactor x i) =
      Matrix.of (fun i j => (nodeFactor x i)⁻¹ * B i j) := by
    ext i j
    simp only [A, B, nodalMatrix, of_apply, div_eq_mul_inv, mul_comm (nodeFactor x i)⁻¹]
  rw [he, det_mul_column _ B, show B.det = _ from det_mul_row v A, prod_inv_distrib, abs_mul,
    abs_inv, abs_prod_nodeFactor, abs_mul, abs_det_nodalMatrix x y hy]
  have h := abs_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hx)
  field_simp

/-- Complete the list of free eigenvalues to a list of prescribed product `P`. -/
def withProduct (P : ℝ) (y : Fin k → ℝ) : Fin (k+1) → ℝ :=
  Fin.cons (P / ∏ j, y j) y

@[simp] theorem withProduct_zero (P : ℝ) (y : Fin k → ℝ) :
    withProduct P y 0 = P / ∏ j, y j := Fin.cons_zero ..

@[simp] theorem withProduct_succ (P : ℝ) (y : Fin k → ℝ) (j : Fin k) :
    withProduct P y j.succ = y j := Fin.cons_succ ..

/-- Squared moduli of the last column above the diagonal in a basis diagonalizing
the old Gram matrix. This formula comes from evaluating the new characteristic
polynomial at the old eigenvalues `x i`. -/
def columnSquares (x : Fin k → ℝ) (P : ℝ) (y : Fin k → ℝ) (i : Fin k) : ℝ :=
  (-1 / (x i * nodeFactor x i)) *
    ((x i - withProduct P y 0) * ∏ l, (x i - y l))

private theorem columnSquares_coord {x y : Fin k → ℝ} (P : ℝ)
    (hx : Function.Injective x) (hx0 : ∀ i, x i ≠ 0) (hy : ∀ j, y j ≠ 0) (i : Fin k) :
    ∃ D : (Fin k → ℝ) →L[ℝ] ℝ, HasFDerivAt (fun z => columnSquares x P z i) D y ∧
      ∀ j, D (Pi.single j 1) = (1 - withProduct P y 0 / y j) *
        (∏ l ∈ univ.erase j, (x i - y l)) / nodeFactor x i := by
  have hprod : (∏ j, y j) ≠ 0 := prod_ne_zero_iff.mpr fun j _ => hy j
  have h₁ := hasFDerivAt_finsetProd (𝕜 := ℝ) (u := univ) (x := y)
  have h₂ := (((hasDerivAt_inv hprod).comp_hasFDerivAt y h₁).const_mul P).const_sub (x i)
  have h₃ := HasFDerivAt.finsetProd (u := univ)
    (g := fun j (z : Fin k → ℝ) => x i - z j)
    (g' := fun j => -ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) j)
    (fun j _ => (hasFDerivAt_apply (𝕜 := ℝ) j y).const_sub (x i))
  have h := (h₂.mul h₃).const_mul (-1 / (x i * nodeFactor x i))
  simp only [Pi.mul_def, Function.comp_def, ← div_eq_mul_inv] at h
  refine ⟨_, h, ?_⟩
  intro j
  simp only [_root_.smul_apply, _root_.add_apply, smul_eq_mul,
    _root_.neg_apply, _root_.sum_apply, ContinuousLinearMap.proj_apply,
    withProduct_zero, Pi.single_apply]
  simp only [mul_ite, mul_zero, neg_ite, neg_zero, sum_ite_eq', mem_univ, ite_true, mul_one]
  have ha := hx0 i
  have hb := nodeFactor_ne_zero hx i
  have hc := hy j
  have hd : (∏ l ∈ univ.erase j, y l) ≠ 0 := prod_ne_zero_iff.mpr fun l _ => hy l
  rw [← mul_prod_erase _ y (mem_univ j), ← mul_prod_erase _ (fun l => x i - y l) (mem_univ j)]
  field_simp
  ring

theorem det_vandermonde_withProduct (P : ℝ) (y : Fin k → ℝ) :
    (vandermonde (withProduct P y)).det =
      (∏ j, (y j - withProduct P y 0)) * (vandermonde y).det := by
  rw [det_vandermonde, det_vandermonde, Fin.prod_univ_succ]
  simp only [Fin.Ioi_zero_eq_map, prod_map, Fin.coe_succEmb, Fin.prod_Ioi_succ,
    withProduct_succ]

/-- The absolute Jacobian on a fixed-product slice is a Vandermonde quotient
times the multiplicative density in the free variables. -/
theorem columnSquares_jacobian {x y : Fin k → ℝ} (P : ℝ)
    (hx : Function.Injective x) (hx0 : ∀ i, x i ≠ 0)
    (hy : Function.Injective y) (hy0 : ∀ j, y j ≠ 0) :
    DifferentiableAt ℝ (columnSquares x P) y ∧
    |(fderiv ℝ (columnSquares x P) y).det| =
      |(vandermonde (withProduct P y)).det| / (|(vandermonde x).det| * |∏ j, y j|) := by
  choose D hD hD' using columnSquares_coord P hx hx0 hy0
  have hd : HasFDerivAt (columnSquares x P) (ContinuousLinearMap.pi D) y :=
    hasFDerivAt_pi.mpr hD
  refine ⟨hd.differentiableAt, ?_⟩
  let v := fun j => 1 - withProduct P y 0 / y j
  have he : LinearMap.toMatrix' (ContinuousLinearMap.pi D).toLinearMap =
      Matrix.of (fun i j => v j * (∏ l ∈ univ.erase j, (x i - y l)) / nodeFactor x i) := by
    ext i j
    exact hD' i j
  have hv : (∏ j, v j) = (∏ j, (y j - withProduct P y 0)) / ∏ j, y j := by
    rw [← prod_div_distrib]
    exact prod_congr rfl fun j _ => (by rw [sub_div, div_self (hy0 j)])
  rw [hd.fderiv]
  change |LinearMap.det (ContinuousLinearMap.pi D).toLinearMap| = _
  rw [← LinearMap.det_toMatrix', he, abs_det_relativeNodal hx hy, hv, abs_div,
    det_vandermonde_withProduct, abs_mul]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Divided difference of the power map, including its polynomial continuation
to equal arguments. -/
def powerDiff (n : ℕ) (a b : ℝ) : ℝ :=
  ∑ i ∈ range n, a ^ i * b ^ (n - 1 - i)

theorem powerDiff_mul (n : ℕ) (a b : ℝ) :
    powerDiff n a b * (a - b) = a ^ n - b ^ n :=
  geom_sum₂_mul a b n

theorem powerDiff_pos {n : ℕ} (hn : 0 < n) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < powerDiff n a b :=
  sum_pos (fun _ _ => by positivity) (nonempty_range_iff.mpr hn.ne')

/-- The weight on singular squares contributed by all unordered pairs. -/
def powerWeight (n : ℕ) (x : Fin k → ℝ) : ℝ :=
  ∏ i, ∏ j ∈ Ioi i, powerDiff n (x j) (x i)

theorem powerWeight_pos {n : ℕ} (hn : 0 < n) {x : Fin k → ℝ} (hx : ∀ i, 0 < x i) :
    0 < powerWeight n x :=
  prod_pos fun _ _ => prod_pos fun _ _ => powerDiff_pos hn (hx _) (hx _)

theorem det_vandermonde_pow (n : ℕ) (x : Fin k → ℝ) :
    (vandermonde (x ^ n)).det = powerWeight n x * (vandermonde x).det := by
  simp only [det_vandermonde, Pi.pow_apply, ← powerDiff_mul, prod_mul_distrib, powerWeight]

theorem withProduct_pow (n : ℕ) (P : ℝ) (y : Fin k → ℝ) :
    withProduct (P ^ n) (y ^ n) = withProduct P y ^ n := by
  ext j
  cases j using Fin.cases <;> simp [prod_pow, div_pow]

theorem injective_pow_pos {n : ℕ} (hn : 0 < n) {x : Fin k → ℝ}
    (hx : Function.Injective x) (hx0 : ∀ i, 0 < x i) : Function.Injective (x ^ n) :=
  fun i j hij => hx ((pow_left_inj₀ (hx0 i).le (hx0 j).le hn.ne').mp hij)

private theorem coordPow_jacobian (n : ℕ) (y : Fin k → ℝ) :
    (fderiv ℝ (fun z : Fin k → ℝ => z ^ n) y).det = (n : ℝ) ^ k * (∏ j, y j) ^ (n - 1) := by
  let D := fun i => ((n : ℝ) * y i ^ (n - 1)) •
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) i
  have hd : HasFDerivAt (fun z : Fin k → ℝ => z ^ n) (ContinuousLinearMap.pi D) y :=
    hasFDerivAt_pi.mpr fun i =>
      (hasDerivAt_pow n (y i)).comp_hasFDerivAt y (hasFDerivAt_apply i y)
  have he : LinearMap.toMatrix' (ContinuousLinearMap.pi D).toLinearMap =
      diagonal (fun i => (n : ℝ) * y i ^ (n - 1)) := by
    ext i j
    change D i (Pi.single j 1) = _
    simp [D, diagonal_apply, Pi.single_apply]
  rw [hd.fderiv]
  change LinearMap.det (ContinuousLinearMap.pi D).toLinearMap = _
  rw [← LinearMap.det_toMatrix', he, det_diagonal, prod_mul_distrib, prod_const, prod_pow,
    card_univ, Fintype.card_fin]

/-- Raising the old and new spectra to the same power changes the column
Jacobian by a ratio of pair weights and one factor of `n` per free variable. -/
theorem columnSquares_pow_jacobian {n : ℕ} (hn : 0 < n) {x y : Fin k → ℝ} {P : ℝ}
    (hp : 0 < P) (hx : Function.Injective x) (hx0 : ∀ i, 0 < x i)
    (hy : Function.Injective y) (hy0 : ∀ j, 0 < y j) :
    let f := columnSquares (x ^ n) (P ^ n) ∘ fun z : Fin k → ℝ => z ^ n
    DifferentiableAt ℝ f y ∧
    |(fderiv ℝ f y).det| =
      ((n : ℝ) ^ k * powerWeight n (withProduct P y) / powerWeight n x) *
      |(fderiv ℝ (columnSquares x P) y).det| := by
  have hp' : 0 < ∏ j, y j := prod_pos fun _ _ => hy0 _
  have hw : ∀ i, 0 < withProduct P y i := by
    intro i
    cases i using Fin.cases
    · rw [withProduct_zero]
      exact div_pos hp hp'
    · rw [withProduct_succ]
      exact hy0 _
  have hd : DifferentiableAt ℝ (fun z : Fin k → ℝ => z ^ n) y := by fun_prop
  have h := columnSquares_jacobian (P ^ n) (injective_pow_pos hn hx hx0)
    (fun i => (pow_pos (hx0 i) n).ne') (injective_pow_pos hn hy hy0)
    (fun i => (pow_pos (hy0 i) n).ne')
  have h' := columnSquares_jacobian P hx (fun i => (hx0 i).ne') hy (fun j => (hy0 j).ne')
  refine ⟨h.1.comp y hd, ?_⟩
  have hcomp (a b : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)) :
      (a.comp b).det = a.det * b.det := LinearMap.det_comp a.toLinearMap b.toLinearMap
  rw [fderiv_comp y h.1 hd, hcomp, abs_mul, coordPow_jacobian,
    h.2, h'.2, withProduct_pow, det_vandermonde_pow, det_vandermonde_pow]
  simp only [Pi.pow_apply, prod_pow, abs_mul, abs_of_pos (powerWeight_pos hn hw),
    abs_of_pos (powerWeight_pos hn hx0), abs_pow, abs_of_pos hp', Nat.abs_cast]
  have he : (∏ j, y j) ^ n = (∏ j, y j) ^ (n - 1) * (∏ j, y j) := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [he]
  have hx' := powerWeight_pos hn hx0
  have hv := abs_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hx)
  field_simp

end Langlands.KazhdanPatterson.KPArchRadial

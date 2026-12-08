import Langlands.Covering.KazhdanPatterson.KPComplexJacquetUnipotentPicture

/-!
# The right derivative on the open cell

For `G` in the principal series of `kpComplexCharacterFamily k s`, the open-cell picture of
`R(X) G` is a multiplication of the picture of `G` by a polynomial in the coordinates plus the
derivative of the picture of `G` along a polynomial vector field. See the paired Markdown.
-/

noncomputable section

open scoped ComplexConjugate Manifold ContDiff Matrix.Norms.Operator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.SeminormBound

open Langlands.Archimedean Langlands.GeneralLinear
open Langlands.KazhdanPatterson.WeightedPolynomial

variable {r : ℕ}

local notation "M" => Matrix (Fin r) (Fin r) ℂ
local notation "G" => Langlands.GeneralLinear r ℂ

/-! ### Derivatives along upper triangular directions on the left -/

/-- The derivative at the identity, along an upper triangular `U`, of the character of the
principal series of `kpComplexCharacterFamily k s`: it only depends on the diagonal of `U`. -/
def charDeriv (k : Fin r → ℤ) (s : Fin r → ℂ) (U : M) : ℂ :=
  ∑ i : Fin r, (2 * ((U i i).re : ℂ) * (s i + (((r : ℂ) - 1) / 2 - ((i : ℕ) : ℂ))) +
    Complex.I * (k i : ℂ) * ((U i i).im : ℂ))

theorem ofReal_exp_cpow (y : ℝ) (w : ℂ) :
    ((Real.exp y : ℝ) : ℂ) ^ w = Complex.exp (y * w) := by
  rw [Complex.ofReal_exp, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
    Complex.log_exp (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le])]

/-- The diagonal units `exp(t dᵢ)`. -/
def expUnits (t : ℝ) (d : Fin r → ℂ) : Fin r → ℂˣ :=
  fun i => Units.mk0 (Complex.exp (t * d i)) (Complex.exp_ne_zero _)

theorem kpComplexCharacter_exp (k : ℤ) (s : ℂ) (t : ℝ) (d : ℂ) :
    kpComplexCharacter k s (Units.mk0 (Complex.exp (t * d)) (Complex.exp_ne_zero _)) =
      Complex.exp (t * (Complex.I * k * d.im + 2 * d.re * s)) := by
  have hnorm : ‖Complex.exp (t * d)‖ = Real.exp (t * d.re) := by
    rw [Complex.norm_exp]; simp
  simp only [kpComplexCharacter, Units.val_mk0, hnorm]
  have h1 : Complex.exp (t * d) / ((Real.exp (t * d.re) : ℝ) : ℂ) =
      Complex.exp (Complex.I * (t * d.im)) := by
    rw [Complex.ofReal_exp, ← Complex.exp_sub]
    congr 1
    apply Complex.ext <;> simp
  have h2 : ((Real.exp (t * d.re) ^ 2 : ℝ) : ℂ) ^ s = Complex.exp ((2 * (t * d.re) : ℝ) * s) := by
    rw [← ofReal_exp_cpow, ← Real.exp_nat_mul]
    norm_num
  rw [h1, h2, ← Complex.exp_int_mul, ← Complex.exp_add]
  congr 1
  push_cast; ring

theorem principalSeriesCharacter_expUnits (k : Fin r → ℤ) (s : Fin r → ℂ) (t : ℝ)
    (d : Fin r → ℂ) :
    principalSeriesCharacter ℂ r (kpComplexCharacterFamily k s) (expUnits t d) =
      Complex.exp (t * charDeriv k s (Matrix.diagonal d)) := by
  unfold principalSeriesCharacter charDeriv
  rw [Finset.mul_sum, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  have hfam : kpComplexCharacterFamily k s (i : ℕ) (expUnits t d i) =
      kpComplexCharacter (k i) (s i) (expUnits t d i) := by
    simp [kpComplexCharacterFamily]
  rw [hfam, expUnits, kpComplexCharacter_exp]
  have hnorm : ‖((Units.mk0 (Complex.exp (t * d i)) (Complex.exp_ne_zero _) : ℂˣ) : ℂ)‖ =
      Real.exp (t * (d i).re) := by
    rw [Units.val_mk0, Complex.norm_exp]; simp
  rw [hnorm, Complex.finrank_real_complex]
  have h2 : ((Real.exp (t * (d i).re) ^ 2 : ℝ) : ℂ) = ((Real.exp (2 * (t * (d i).re)) : ℝ) : ℂ) := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [show (Real.exp (t * (d i).re) ^ (2 : ℕ) : ℝ) = Real.exp (t * (d i).re) ^ 2 from rfl, h2,
    ofReal_exp_cpow, ← Complex.exp_add]
  congr 1
  simp only [Matrix.diagonal_apply_eq]
  push_cast; ring

/-- The curve `t ↦ diag(exp(t dᵢ))`. -/
def diagCurve (d : Fin r → ℂ) (t : ℝ) : M := Matrix.diagonal fun i => Complex.exp (t * d i)

theorem diagCurve_eq_sum (d : Fin r → ℂ) (t : ℝ) :
    diagCurve d t = ∑ i : Fin r, Complex.exp (t * d i) • Matrix.single i i (1 : ℂ) := by
  ext a b
  simp only [diagCurve, Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases h : a = b
  · subst h; simp
  · simp only [h, ite_false]
    refine (Finset.sum_eq_zero fun x _ => ?_).symm
    rw [ite_eq_right_iff]
    rintro ⟨rfl, rfl⟩
    exact absurd rfl h

theorem hasDerivAt_diagCurve (d : Fin r → ℂ) :
    HasDerivAt (diagCurve d) (Matrix.diagonal d) 0 := by
  have hsum : Matrix.diagonal d = ∑ i : Fin r, d i • Matrix.single i i (1 : ℂ) := by
    ext a b
    simp only [Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases h : a = b
    · subst h; simp
    · simp only [h, ite_false]
      refine (Finset.sum_eq_zero fun x _ => ?_).symm
      rw [ite_eq_right_iff]
      rintro ⟨rfl, rfl⟩
      exact absurd rfl h
  have hfun : diagCurve d = fun t : ℝ =>
      ∑ i : Fin r, Complex.exp (t * d i) • Matrix.single i i (1 : ℂ) := by
    funext t; exact diagCurve_eq_sum d t
  rw [hfun, hsum]
  apply HasDerivAt.fun_sum
  intro i _
  have he : HasDerivAt (fun t : ℝ => Complex.exp (t * d i)) (d i) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * d i) (d i) 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const (d i)
    simpa using h1.cexp
  exact he.smul_const _

theorem diagCurve_mul_eq (d : Fin r → ℂ) (t : ℝ) (g : G) :
    diagCurve d t * (g : M) = ((Iwasawa.diagonalUnits (expUnits t d) * g : G) : M) := by
  rw [Units.val_mul, Iwasawa.diagonalUnits_val]
  rfl

/-- The left derivative along a diagonal direction is multiplication by `charDeriv`. -/
theorem fderiv_diagonal_mul {k : Fin r → ℤ} {s : Fin r → ℂ} {f : G → ℂ}
    (hf : f ∈ principalSeries ℂ r (kpComplexCharacterFamily k s)) (d : Fin r → ℂ) (g : G) :
    fderiv ℝ (unitsExtension f) (g : M) (Matrix.diagonal d * g) =
      charDeriv k s (Matrix.diagonal d) * f g := by
  have hcurve : HasDerivAt (fun t : ℝ => diagCurve d t * (g : M)) (Matrix.diagonal d * g) 0 :=
    (hasDerivAt_diagCurve d).mul_const (g : M)
  have h0 : diagCurve d 0 * (g : M) = g := by
    simp [diagCurve]
  have hd := (differentiableAt_unitsExtension hf.1 (Units.isUnit g)).hasFDerivAt
  rw [← h0] at hd
  have H1 := hd.comp_hasDerivAt (0 : ℝ) hcurve
  have hval : ∀ t : ℝ, unitsExtension f (diagCurve d t * (g : M)) =
      Complex.exp (t * charDeriv k s (Matrix.diagonal d)) * f g := by
    intro t
    rw [diagCurve_mul_eq, unitsExtension_val]
    have := hf.2 (expUnits t d) 1 g
    rw [OneMemClass.coe_one, mul_one, principalSeriesCharacter_expUnits] at this
    exact this
  have H2 : HasDerivAt (fun t : ℝ => Complex.exp (t * charDeriv k s (Matrix.diagonal d)) * f g)
      (charDeriv k s (Matrix.diagonal d) * f g) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * charDeriv k s (Matrix.diagonal d))
        (charDeriv k s (Matrix.diagonal d)) 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const
        (charDeriv k s (Matrix.diagonal d))
    simpa using h1.cexp.mul_const (f g)
  have H1' : HasDerivAt (fun t : ℝ => Complex.exp (t * charDeriv k s (Matrix.diagonal d)) * f g)
      (fderiv ℝ (unitsExtension f) (diagCurve d 0 * (g : M)) (Matrix.diagonal d * g)) 0 := by
    have := H1
    simp only [Function.comp_def, hval] at this
    exact this
  rw [h0] at H1'
  exact H1'.unique H2

/-- The left derivative along a strictly upper triangular direction vanishes. -/
theorem fderiv_strictUpper_mul {k : Fin r → ℤ} {s : Fin r → ℂ} {f : G → ℂ}
    (hf : f ∈ principalSeries ℂ r (kpComplexCharacterFamily k s)) (N : M)
    (hN : UpperUnipotentFactorization.StrictUpper N) (g : G) :
    fderiv ℝ (unitsExtension f) (g : M) (N * g) = 0 := by
  have hcurve : HasDerivAt (fun t : ℝ => (1 + t • N) * (g : M)) (N * g) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (1 : M) + t • N) N 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const N).const_add (1 : M)
    simpa using h1.mul_const (g : M)
  have h0 : (1 + (0 : ℝ) • N) * (g : M) = g := by simp
  have hd := (differentiableAt_unitsExtension hf.1 (Units.isUnit g)).hasFDerivAt
  rw [← h0] at hd
  have H1 := hd.comp_hasDerivAt (0 : ℝ) hcurve
  have hone : principalSeriesCharacter ℂ r (kpComplexCharacterFamily k s) 1 = 1 := by
    have h := principalSeriesCharacter_expUnits k s 0 0
    have hu : expUnits 0 (0 : Fin r → ℂ) = 1 := by
      funext i; ext; simp [expUnits]
    rw [hu] at h
    simpa [charDeriv] using h
  have hval : ∀ t : ℝ, unitsExtension f ((1 + t • N) * (g : M)) = f g := by
    intro t
    have hNt : UpperUnipotentFactorization.StrictUpper (t • N) := by
      intro i j hij; simp [hN i j hij]
    have hmat : (1 + t • N) * (g : M) =
        ((Iwasawa.diagonalUnits (1 : Fin r → ℂˣ) * (upperUnipotentOfStrict (t • N) hNt : G) * g :
          G) : M) := by
      rw [map_one, one_mul, Units.val_mul, upperUnipotentOfStrict_val]
    rw [hmat, unitsExtension_val, hf.2, hone, one_mul]
  have H1' : HasDerivAt (fun _ : ℝ => f g)
      (fderiv ℝ (unitsExtension f) ((1 + (0 : ℝ) • N) * (g : M)) (N * g)) 0 := by
    have := H1
    simp only [Function.comp_def, hval] at this
    exact this
  rw [h0] at H1'
  exact H1'.unique (hasDerivAt_const _ _)

/-- The left derivative along an upper triangular direction is multiplication by
`charDeriv`. -/
theorem fderiv_upper_mul_eq {k : Fin r → ℤ} {s : Fin r → ℂ} {f : G → ℂ}
    (hf : f ∈ principalSeries ℂ r (kpComplexCharacterFamily k s)) (U : M)
    (hU : ∀ i j : Fin r, j < i → U i j = 0) (g : G) :
    fderiv ℝ (unitsExtension f) (g : M) (U * g) = charDeriv k s U * f g := by
  set D := Matrix.diagonal fun i => U i i
  have hN : UpperUnipotentFactorization.StrictUpper (U - D) := by
    intro i j hij
    rcases (not_lt.mp hij).lt_or_eq with h | h
    · simp [D, hU i j h, Matrix.diagonal_apply_ne _ h.ne']
    · subst h; simp [D]
  have hsplit : U * (g : M) = D * g + (U - D) * g := by
    rw [← add_mul, add_sub_cancel]
  rw [hsplit, map_add, fderiv_diagonal_mul hf, fderiv_strictUpper_mul hf _ hN, add_zero]
  congr 1
  simp [charDeriv]

/-! ### The first-order formula -/

/-- The inverse of the unipotent matrix with coordinates `x`. -/
def nInvMat (x : Coord r → ℂ) : M := evalMat x (nInv false)

theorem unipMat_mul_nInvMat (x : Coord r → ℂ) : unipMat x * nInvMat x = 1 := by
  rw [nInvMat, ← evalMat_nHat_false, ← map_mul, nHat_mul_nInv, map_one]

theorem nInvMat_mul_unipMat (x : Coord r → ℂ) : nInvMat x * unipMat x = 1 := by
  rw [nInvMat, ← evalMat_nHat_false, ← map_mul, nInv_mul_nHat, map_one]

/-- The conjugate `n(x) X n(x)⁻¹`. -/
def conjMat (X : M) (x : Coord r → ℂ) : M := unipMat x * X * nInvMat x

/-- The strictly upper triangular part of a matrix. -/
def suPart (A : M) : M := fun i j => if i < j then A i j else 0

/-- The vector field of the first-order formula, as a strictly upper triangular matrix. -/
def vMat (X : M) (x : Coord r → ℂ) : M := suPart (conjMat X x) * unipMat x

theorem vMat_strictUpper (X : M) (x : Coord r → ℂ) (i j : Fin r) (h : ¬ i < j) :
    vMat X x i j = 0 := by
  rw [vMat, Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro c _
  by_cases hic : i < c
  · have hcj : j < c := lt_of_le_of_lt (not_lt.mp h) hic
    rw [unipMat_apply]
    simp [not_lt.mpr hcj.le, hcj.ne']
  · simp [suPart, hic]

/-- The upper triangular matrix `w₀ L w₀` with `L` the lower part of `n(x) X n(x)⁻¹`. -/
def upperMat (X : M) (x : Coord r → ℂ) : M :=
  ((weylLong r ℂ : G) : M) * (conjMat X x - suPart (conjMat X x)) * ((weylLong r ℂ : G) : M)

theorem weylLong_mat_mul_self : ((weylLong r ℂ : G) : M) * ((weylLong r ℂ : G) : M) = 1 := by
  rw [← Units.val_mul, weylLong_mul_self, Units.val_one]

theorem upperMat_apply (X : M) (x : Coord r → ℂ) (i j : Fin r) :
    upperMat X x i j = (conjMat X x - suPart (conjMat X x)) i.rev j.rev := by
  have h1 : ∀ (A : M) (p q : Fin r), (((weylLong r ℂ : G) : M) * A) p q = A p.rev q := by
    intro A p q
    rw [Matrix.mul_apply, Finset.sum_eq_single p.rev]
    · simp [weylLong_entry]
    · intro c _ hc
      simp only [weylLong_entry, ite_mul, one_mul, zero_mul, ite_eq_right_iff]
      intro h
      exact absurd (by rw [← h, Fin.rev_rev]) hc
    · simp
  have h2 : ∀ (A : M) (p q : Fin r), (A * ((weylLong r ℂ : G) : M)) p q = A p q.rev := by
    intro A p q
    rw [Matrix.mul_apply, Finset.sum_eq_single q.rev]
    · simp [weylLong_entry]
    · intro c _ hc
      simp only [weylLong_entry, mul_ite, mul_one, mul_zero, ite_eq_right_iff]
      intro h
      exact absurd h.symm hc
    · simp
  rw [upperMat, h2, h1]

theorem upperMat_upper (X : M) (x : Coord r → ℂ) (i j : Fin r) (h : j < i) :
    upperMat X x i j = 0 := by
  rw [upperMat_apply]
  have h' : i.rev < j.rev := Fin.rev_lt_rev.mpr h
  simp [suPart, h']

/-- **The first-order formula.** -/
theorem nPic_rightDerivative {k : Fin r → ℤ} {s : Fin r → ℂ} {f : G → ℂ}
    (hf : f ∈ principalSeries ℂ r (kpComplexCharacterFamily k s)) (X : M) (x : Coord r → ℂ) :
    nPic (rightDerivative (matrixModel ℂ r) X f) x =
      charDeriv k s (upperMat X x) * nPic f x + fderiv ℝ (nPic f) x (coordsOf (vMat X x)) := by
  set w : M := ((weylLong r ℂ : G) : M) with hw
  have hg : ((weylLong r ℂ * unip x : G) : M) = w * unipMat x := by
    rw [Units.val_mul, unip_val]
  have hsplit : w * unipMat x * X = upperMat X x * (w * unipMat x) + w * vMat X x := by
    have h1 : unipMat x * X = conjMat X x * unipMat x := by
      rw [conjMat, mul_assoc, mul_assoc, nInvMat_mul_unipMat, mul_one]
    calc w * unipMat x * X = w * (conjMat X x * unipMat x) := by rw [mul_assoc, h1]
      _ = w * ((conjMat X x - suPart (conjMat X x)) + suPart (conjMat X x)) * unipMat x := by
          rw [sub_add_cancel, mul_assoc]
      _ = (w * (conjMat X x - suPart (conjMat X x)) * w) * (w * unipMat x) +
            w * vMat X x := by
          rw [vMat, mul_add, add_mul]
          congr 1
          · rw [mul_assoc (w * _) w, ← mul_assoc w w, weylLong_mat_mul_self, one_mul]
          · rw [mul_assoc]
  rw [nPic, rightDerivative_eq_fderiv hf.1, hg, hsplit, map_add, ← hg,
    fderiv_upper_mul_eq hf _ (upperMat_upper X x), fderiv_nPic_apply hf.1,
    matOf_coordsOf (vMat_strictUpper X x), hg]
  rfl

end Langlands.KazhdanPatterson.SeminormBound

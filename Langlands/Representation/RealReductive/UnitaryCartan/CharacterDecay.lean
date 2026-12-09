import Langlands.Representation.RealReductive.UnitaryCartan.EllipticRestriction
import Langlands.Representation.RealReductive.UnitaryCartan.CasimirShift
import Langlands.Representation.RealReductive.UnitaryCartan.TorusSchurAnalysis
import Langlands.Representation.RealReductive.UnitaryCartan.WeylClasses
import Langlands.Representation.RankinSelberg.UnitaryExponentBound

/-!
# Characters as functions of the characteristic polynomial, and decay of character coefficients

For `G = productUnitaryGroup ι n p` this file writes the characters `unitaryCharacter ι n p λ`
as smooth functions of the characteristic polynomial coefficients
(`unitaryCharacter_eq_coeffCharacter`, `contDiff_coeffCharacter`), identifies them with the
torus Schur functions on the diagonal torus (`unitaryCharacter_torusPoint`), and proves the
rapid decay of the character coefficients `∫_G f · conj(χ_λ)` of a test function with the
non-elliptic vanishing property (`exists_character_decay`), assuming the Casimir shift
(`UnitaryCasimirShiftStatement`) and the bound for the torus Schur functions
(`TorusSchurDerivativeBoundStatement`).
-/

namespace Langlands.RealReductive

open MeasureTheory MeasureTheory.Measure Set Filter _root_.Polynomial
open scoped _root_.Topology ContDiff _root_.Polynomial Matrix

noncomputable section

section Coefficients

variable {n : ℕ}

theorem contDiff_coeff_coeffPolynomial (k : ℕ) :
    ContDiff ℝ ∞ fun z : Fin n → ℂ => (coeffPolynomial z).coeff k := by
  simp only [coeffPolynomial, coeff_add, finsetSum_coeff, coeff_C_mul_X_pow]
  refine contDiff_const.add (ContDiff.sum fun i _ => ?_)
  by_cases h : k = (i : ℕ)
  · have hi : ContDiff ℝ ∞ fun z : Fin n → ℂ => z i := contDiff_pi.1 contDiff_id i
    simpa [h] using hi
  · simpa [h] using contDiff_const

theorem contDiff_coeff_reverse_coeffPolynomial (j : ℕ) :
    ContDiff ℝ ∞ fun z : Fin n → ℂ => (coeffPolynomial z).reverse.coeff j := by
  simp only [coeff_reverse, natDegree_coeffPolynomial]
  exact contDiff_coeff_coeffPolynomial _

theorem constantCoeff_reverse_coeffPolynomial (z : Fin n → ℂ) :
    PowerSeries.constantCoeff (((coeffPolynomial z).reverse : ℂ[X]) : PowerSeries ℂ) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, coeff_zero_reverse,
    (coeffPolynomial_monic z).leadingCoeff]

theorem contDiff_coeff_inv_reverse_coeffPolynomial (k : ℕ) :
    ContDiff ℝ ∞ fun z : Fin n → ℂ =>
      PowerSeries.coeff k ((((coeffPolynomial z).reverse : ℂ[X]) : PowerSeries ℂ)⁻¹) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    simp only [PowerSeries.coeff_inv k, constantCoeff_reverse_coeffPolynomial, inv_one,
      Polynomial.coeff_coe]
    by_cases hk : k = 0
    · simp only [hk, ite_true]
      exact contDiff_const
    · simp only [hk, ite_false]
      refine contDiff_const.mul (ContDiff.sum fun x _ => ?_)
      by_cases hx : x.2 < k
      · simp only [hx, ite_true]
        exact (contDiff_coeff_reverse_coeffPolynomial x.1).mul (ih x.2 hx)
      · simp only [hx, ite_false]
        exact contDiff_const

/-- The complete homogeneous symmetric function `h_k` of the roots of `coeffPolynomial z`: the
coefficient of `t ^ k` in the inverse of the reverse polynomial `∏_a (1 - r_a t)`, and `0` for
`k < 0`. -/
def coeffCompleteSymm (z : Fin n → ℂ) (k : ℤ) : ℂ :=
  if 0 ≤ k then
    PowerSeries.coeff k.toNat ((((coeffPolynomial z).reverse : ℂ[X]) : PowerSeries ℂ)⁻¹)
  else 0

theorem contDiff_coeffCompleteSymm (k : ℤ) :
    ContDiff ℝ ∞ fun z : Fin n → ℂ => coeffCompleteSymm z k := by
  unfold coeffCompleteSymm
  by_cases hk : 0 ≤ k
  · simp only [hk, ite_true]
    exact contDiff_coeff_inv_reverse_coeffPolynomial _
  · simp only [hk, ite_false]
    exact contDiff_const

/-- `(-1) ^ n` times the constant coefficient of `coeffPolynomial z`: the determinant of a matrix
whose characteristic polynomial is `coeffPolynomial z`. -/
def detCoeff (z : Fin n → ℂ) : ℂ := (-1) ^ n * (coeffPolynomial z).coeff 0

/-- `w ^ m` for `m ≥ 0` and `conj(w) ^ (-m)` for `m < 0`; it is the integer power `w ^ m` when
`w conj(w) = 1`. -/
def unitPow (w : ℂ) (m : ℤ) : ℂ :=
  if 0 ≤ m then w ^ m.toNat else starRingEnd ℂ w ^ (-m).toNat

theorem unitPow_eq_zpow {w : ℂ} (hw : w * starRingEnd ℂ w = 1) (m : ℤ) :
    unitPow w m = w ^ m := by
  unfold unitPow
  split_ifs with hm
  · rw [← zpow_natCast, Int.toNat_of_nonneg hm]
  · rw [eq_inv_of_mul_eq_one_right hw, inv_pow, ← zpow_natCast,
      Int.toNat_of_nonneg (by omega : 0 ≤ -m), ← zpow_neg, neg_neg]

theorem contDiff_det_of {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    {M : E → Matrix (Fin m) (Fin m) ℂ} (hM : ∀ a b, ContDiff ℝ ∞ fun x => M x a b) :
    ContDiff ℝ ∞ fun x => (M x).det := by
  simp only [Matrix.det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun a _ => hM _ _)

end Coefficients

section Character

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- The character of highest weights `λ` as a function of the coefficient families: the product
over `i` of `unitPow (det_i) m_i · det (h_{λ_{i a} - m_i - a + b})_{a, b}`, computed from
`coeffPolynomial (z i)`, with `m_i = lastWeight (λ i)`. -/
def coeffCharacter (lam : ι → Fin n → ℤ) (z : ι → Fin n → ℂ) : ℂ :=
  ∏ i, unitPow (detCoeff (z i)) (lastWeight (lam i)) *
    (Matrix.of fun a b : Fin n =>
      coeffCompleteSymm (z i) (lam i a - lastWeight (lam i) - (a : ℤ) + (b : ℤ))).det

theorem contDiff_coeffCharacter (lam : ι → Fin n → ℤ) : ContDiff ℝ ∞ (coeffCharacter lam) := by
  unfold coeffCharacter
  refine contDiff_prod fun i _ => ContDiff.mul ?_ ?_
  · have hd : ContDiff ℝ ∞ fun z : ι → Fin n → ℂ => detCoeff (z i) :=
      contDiff_const.mul ((contDiff_coeff_coeffPolynomial 0).comp (contDiff_pi.1 contDiff_id i))
    unfold unitPow
    by_cases hm : 0 ≤ lastWeight (lam i)
    · simp only [hm, ite_true]
      exact hd.pow _
    · simp only [hm, ite_false]
      exact (Complex.conjCLE.contDiff.comp hd).pow _
  · refine contDiff_det_of fun a b => ?_
    simp only [Matrix.of_apply]
    exact (contDiff_coeffCompleteSymm _).comp (contDiff_pi.1 contDiff_id i)

end Character

attribute [local instance] productMatricesNormedRing productMatricesNormedAlgebra
  productMatrices_completeSpace

variable {ι : Type*} [Fintype ι] {n : ℕ} {p : ι → ℕ}

local notation "G" => productUnitaryGroup ι n p

omit [Fintype ι] in
theorem det_mul_star_det_unitaryMatrices (g : G) (i : ι) :
    (unitaryMatrices ι n p g i).det * starRingEnd ℂ (unitaryMatrices ι n p g i).det = 1 := by
  set M := unitaryMatrices ι n p g i
  set J := Langlands.Shimura.signatureMatrix n (p i)
  have hJJ : J * J = 1 := Langlands.Shimura.signatureMatrix_sq n (p i)
  have hunit : M * (J * Mᴴ * J) = 1 := by
    have h := ((productUnitaryInvolution ι n p).mem_unitary_iff
      (g : (ProductMatrices ι n)ˣ)).1 g.2
    exact congrFun h i
  have h := congrArg Matrix.det hunit
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose,
    Matrix.det_one] at h
  have hJ : J.det * J.det = 1 := by rw [← Matrix.det_mul, hJJ, Matrix.det_one]
  change M.det * star M.det = 1
  linear_combination h - (M.det * star M.det) * hJ

omit [Fintype ι] in
theorem coeffPolynomial_charpolyCoeffs (g : G) (i : ι) :
    coeffPolynomial (charpolyCoeffs ι n p g i) = (unitaryMatrices ι n p g i).charpoly :=
  (charpoly_eq_coeffPolynomial _).symm

omit [Fintype ι] in
theorem unitaryCompleteSymm_eq_coeffCompleteSymm (g : G) (i : ι) (k : ℤ) :
    unitaryCompleteSymm ι n p g i k = coeffCompleteSymm (charpolyCoeffs ι n p g i) k := by
  rw [unitaryCompleteSymm, coeffCompleteSymm, coeffPolynomial_charpolyCoeffs]

omit [Fintype ι] in
theorem det_eq_detCoeff (g : G) (i : ι) :
    (unitaryMatrices ι n p g i).det = detCoeff (charpolyCoeffs ι n p g i) := by
  rw [detCoeff, coeffPolynomial_charpolyCoeffs, Matrix.det_eq_sign_charpoly_coeff,
    Fintype.card_fin]

/-- On `G`, the character `χ_λ` is the function `coeffCharacter λ` of the characteristic
polynomial coefficients. -/
theorem unitaryCharacter_eq_coeffCharacter (lam : ι → Fin n → ℤ) (g : G) :
    unitaryCharacter ι n p lam g = coeffCharacter lam (charpolyCoeffs ι n p g) := by
  unfold unitaryCharacter coeffCharacter
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← det_eq_detCoeff, unitPow_eq_zpow (det_mul_star_det_unitaryMatrices g i)]
  congr 2
  ext a b
  simp only [Matrix.of_apply, unitaryCompleteSymm_eq_coeffCompleteSymm]

/-- The complex conjugate of `coeffCharacter λ`; on `G`, `conj(χ_λ) = coeffCharacterConj λ ∘ χ`. -/
def coeffCharacterConj (lam : ι → Fin n → ℤ) (z : ι → Fin n → ℂ) : ℂ :=
  starRingEnd ℂ (coeffCharacter lam z)

theorem contDiff_coeffCharacterConj (lam : ι → Fin n → ℤ) :
    ContDiff ℝ ∞ (coeffCharacterConj lam) :=
  Complex.conjCLE.contDiff.comp (contDiff_coeffCharacter lam)

theorem star_unitaryCharacter_eq (lam : ι → Fin n → ℤ) (g : G) :
    starRingEnd ℂ (unitaryCharacter ι n p lam g) =
      coeffCharacterConj lam (charpolyCoeffs ι n p g) := by
  rw [coeffCharacterConj, unitaryCharacter_eq_coeffCharacter]

/-! ### The characters on the diagonal torus -/

theorem reverse_X_sub_C_complex (c : ℂ) : (X - C c : ℂ[X]).reverse = 1 - C c * X := by
  have hX : (X : ℂ[X]).reverse = 1 := by rw [← mul_one X, reverse_X_mul, ← C_1, reverse_C]
  rw [sub_eq_add_neg, ← C_neg, reverse_add_C, hX, natDegree_X, pow_one, C_neg, neg_mul,
    ← sub_eq_add_neg]

theorem reverse_prod_X_sub_C_complex {σ : Type*} (s : Finset σ) (d : σ → ℂ) :
    (∏ a ∈ s, (X - C (d a))).reverse = ∏ a ∈ s, (1 - C (d a) * X) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, ← C_1, reverse_C]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, reverse_mul_of_domain, ih,
      reverse_X_sub_C_complex]

omit [Fintype ι] in
/-- At the torus point with angles `θ`, the complete symmetric functions of the eigenvalues of the
factor `i` are the complete symmetric polynomials evaluated at the `circlePoint (θ (i, a))`. -/
theorem unitaryCompleteSymm_torusPoint (θ : TorusAngles ι n) (i : ι) (k : ℤ) :
    unitaryCompleteSymm ι n p (torusPoint ι n p θ) i k =
      MvPolynomial.eval (fun a : Fin n => circlePoint (θ (i, a)))
        (Langlands.GeneralLinear.Spherical.completeSymm (Fin n) ℂ k) := by
  unfold unitaryCompleteSymm Langlands.GeneralLinear.Spherical.completeSymm
  split_ifs with hk
  · have hdiag : unitaryMatrices ι n p (torusPoint ι n p θ) i =
        Matrix.diagonal fun a => circlePoint (θ (i, a)) := rfl
    set d : Fin n → ℂ := fun a => circlePoint (θ (i, a)) with hd
    rw [hdiag, Matrix.charpoly_diagonal, reverse_prod_X_sub_C_complex]
    have key := Langlands.RankinSelberg.UnramifiedUnitary.hsymm_series_mul_prod d 1
    have hcoe : ((∏ a : Fin n, (1 - C (d a) * X) : ℂ[X]) : PowerSeries ℂ) =
        ∏ a : Fin n, (1 - PowerSeries.C (d a * 1) * PowerSeries.X) := by
      rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
      refine Finset.prod_congr rfl fun a _ => ?_
      rw [map_sub, map_one, map_mul, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X, mul_one]
    have hc0 : PowerSeries.constantCoeff
        ((∏ a : Fin n, (1 - C (d a) * X) : ℂ[X]) : PowerSeries ℂ) ≠ 0 := by
      rw [hcoe, map_prod]
      simp
    have hinv : ((∏ a : Fin n, (1 - C (d a) * X) : ℂ[X]) : PowerSeries ℂ)⁻¹ =
        PowerSeries.mk fun m => (1 : ℂ) ^ m * MvPolynomial.eval d (MvPolynomial.hsymm (Fin n) ℂ m) := by
      symm
      rw [PowerSeries.eq_inv_iff_mul_eq_one hc0, hcoe]
      exact key
    rw [hinv, PowerSeries.coeff_mk, one_pow, one_mul]
  · simp

/-- On the diagonal torus, the character `χ_λ` is the torus Schur function `s_λ`. -/
theorem unitaryCharacter_torusPoint (lam : ι → Fin n → ℤ) (θ : TorusAngles ι n) :
    unitaryCharacter ι n p lam (torusPoint ι n p θ) = torusSchurValue ι n lam θ := by
  unfold unitaryCharacter torusSchurValue
  refine Finset.prod_congr rfl fun i _ => ?_
  have hdiag : unitaryMatrices ι n p (torusPoint ι n p θ) i =
      Matrix.diagonal fun a => circlePoint (θ (i, a)) := rfl
  have hm : lastWeight (lam i) = torusLastWeight (lam i) := rfl
  rw [hdiag, Matrix.det_diagonal, hm, Langlands.GeneralLinear.Spherical.jacobiTrudi,
    RingHom.map_det]
  congr 1
  congr 1
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
    unitaryCompleteSymm_torusPoint, ← hm]

/-- At a regular elliptic point, `χ_λ` takes the value of the torus Schur function at some
angles. -/
theorem exists_unitaryCharacter_eq_torusSchurValue {g : G} (hreg : IsRegularPoint ι n p g)
    (hell : IsEllipticPoint ι n p g) (lam : ι → Fin n → ℤ) :
    ∃ θ : TorusAngles ι n, unitaryCharacter ι n p lam g = torusSchurValue ι n lam θ := by
  obtain ⟨θ, hθ⟩ := exists_isConj_torusPoint p hreg hell
  refine ⟨θ, ?_⟩
  have hs : IsStablyConjugate ι n p g (torusPoint ι n p θ) :=
    (productUnitaryGroup ι n p).subtype.map_isConj hθ
  have hc : charpolyCoeffs ι n p g = charpolyCoeffs ι n p (torusPoint ι n p θ) := by
    funext i k
    show (unitaryMatrices ι n p g i).charpoly.coeff k =
      (unitaryMatrices ι n p (torusPoint ι n p θ) i).charpoly.coeff k
    rw [IsStablyConjugate.charpoly_eq p hs i]
  rw [unitaryCharacter_eq_coeffCharacter, hc, ← unitaryCharacter_eq_coeffCharacter,
    unitaryCharacter_torusPoint]

/-! ### Positivity of the Casimir eigenvalue -/

omit [Fintype ι] in
theorem sum_mul_rho_nonneg {μ : Fin n → ℤ} (hμ : Antitone μ) :
    0 ≤ ∑ a : Fin n, (μ a : ℝ) * ((n : ℝ) - 1 - 2 * (a : ℝ)) := by
  set S := ∑ a : Fin n, (μ a : ℝ) * ((n : ℝ) - 1 - 2 * (a : ℝ)) with hS
  have hrev : S = ∑ a : Fin n, (μ (Fin.rev a) : ℝ) * ((n : ℝ) - 1 - 2 * ((Fin.rev a : ℕ) : ℝ)) :=
    (Equiv.sum_comp Fin.revPerm
      (fun a : Fin n => (μ a : ℝ) * ((n : ℝ) - 1 - 2 * (a : ℝ)))).symm
  have hcast : ∀ a : Fin n, ((Fin.rev a : ℕ) : ℝ) = (n : ℝ) - 1 - (a : ℝ) := by
    intro a
    rw [Fin.val_rev, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    ring
  have h2 : 2 * S = ∑ a : Fin n,
      ((μ a : ℝ) - (μ (Fin.rev a) : ℝ)) * (((Fin.rev a : ℕ) : ℝ) - (a : ℝ)) := by
    rw [two_mul]
    nth_rewrite 2 [hrev]
    rw [hS, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hcast]
    ring
  have hterm : ∀ a : Fin n,
      0 ≤ ((μ a : ℝ) - (μ (Fin.rev a) : ℝ)) * (((Fin.rev a : ℕ) : ℝ) - (a : ℝ)) := by
    intro a
    rcases le_total a (Fin.rev a) with h | h
    · have h1 : (μ (Fin.rev a) : ℝ) ≤ μ a := by exact_mod_cast hμ h
      have h2 : ((a : ℕ) : ℝ) ≤ ((Fin.rev a : ℕ) : ℝ) := by exact_mod_cast h
      exact mul_nonneg (by linarith) (by linarith)
    · have h1 : (μ a : ℝ) ≤ μ (Fin.rev a) := by exact_mod_cast hμ h
      have h2 : ((Fin.rev a : ℕ) : ℝ) ≤ ((a : ℕ) : ℝ) := by exact_mod_cast h
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  have := Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) => hterm a
  linarith

/-- For non-increasing weights, the Casimir eigenvalue dominates the sum of the squares of the
weights. -/
theorem sum_sq_le_unitaryCasimirEigenvalue {lam : ι → Fin n → ℤ} (hlam : ∀ i, Antitone (lam i)) :
    ∑ i, ∑ a : Fin n, (lam i a : ℝ) ^ 2 ≤ unitaryCasimirEigenvalue lam := by
  unfold unitaryCasimirEigenvalue
  have h : ∀ i, ∑ a : Fin n, (lam i a : ℝ) * ((lam i a : ℝ) + (n : ℝ) - 1 - 2 * (a : ℝ)) =
      ∑ a : Fin n, (lam i a : ℝ) ^ 2 +
        ∑ a : Fin n, (lam i a : ℝ) * ((n : ℝ) - 1 - 2 * (a : ℝ)) := by
    intro i
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  simp only [h, Finset.sum_add_distrib]
  have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sum_mul_rho_nonneg (hlam i)
  linarith

/-- `(1 + ∑ |λ|)² ≤ 2 (1 + |ι| n) (1 + ∑ λ²)`. -/
theorem one_add_sum_abs_sq_le (lam : ι → Fin n → ℤ) :
    (1 + ∑ i, ∑ a : Fin n, |(lam i a : ℝ)|) ^ 2 ≤
      2 * (1 + (Fintype.card ι * n : ℝ)) * (1 + ∑ i, ∑ a : Fin n, (lam i a : ℝ) ^ 2) := by
  set S := ∑ i, ∑ a : Fin n, |(lam i a : ℝ)| with hS
  set Q := ∑ i, ∑ a : Fin n, (lam i a : ℝ) ^ 2 with hQ
  have hS' : S = ∑ x : ι × Fin n, |(lam x.1 x.2 : ℝ)| := by
    rw [hS, ← Finset.univ_product_univ, Finset.sum_product]
  have hQ' : Q = ∑ x : ι × Fin n, |(lam x.1 x.2 : ℝ)| ^ 2 := by
    rw [hQ, ← Finset.univ_product_univ, Finset.sum_product]
    simp only [sq_abs]
  have hcs : S ^ 2 ≤ (Fintype.card ι * n : ℝ) * Q := by
    rw [hS', hQ']
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (ι × Fin n)))
      (f := fun x => |(lam x.1 x.2 : ℝ)|)
    simpa [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] using this
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => sq_nonneg _
  have hN : (0 : ℝ) ≤ Fintype.card ι * n := by positivity
  nlinarith [sq_nonneg (S - 1)]

/-! ### Rapid decay of the character coefficients -/

/-- Iterating the Casimir shift `k` times: a test function with the smooth non-elliptic vanishing
property whose character coefficients are those of `f` multiplied by `(1 + c(λ)) ^ k`. -/
theorem exists_casimir_iterate (hcas : UnitaryCasimirShiftStatement ι n p)
    (μG : Measure G) [IsHaarMeasure μG] {f : G → ℂ} (hf : IsTestFunction ι n p f)
    (hv : HasSmoothNonEllipticCoeffVanishing ι n p μG f) (k : ℕ) :
    ∃ fk : G → ℂ, IsTestFunction ι n p fk ∧ HasSmoothNonEllipticCoeffVanishing ι n p μG fk ∧
      ∀ lam : ι → Fin n → ℤ, (∀ i, Antitone (lam i)) →
        ∫ g, fk g * starRingEnd ℂ (unitaryCharacter ι n p lam g) ∂μG =
          (1 + (unitaryCasimirEigenvalue lam : ℂ)) ^ k *
            ∫ g, f g * starRingEnd ℂ (unitaryCharacter ι n p lam g) ∂μG := by
  induction k with
  | zero => exact ⟨f, hf, hv, fun lam _ => by rw [pow_zero, one_mul]⟩
  | succ k ih =>
    obtain ⟨fk, hfk, hvk, hk⟩ := ih
    obtain ⟨f', hf', h1, h2⟩ := hcas μG fk hfk
    refine ⟨f', hf', ?_, fun lam hlam => by rw [h1 lam hlam, hk lam hlam, pow_succ]; ring⟩
    intro φ hφ hs
    obtain ⟨ψ, hψ, hψs, hψe⟩ := h2 φ hφ
    have h0 := hvk ψ hψ fun g hg => hs g (hψs hg)
    exact hψe.trans h0

/-- **Rapid decay of the character coefficients.** For a test function `f` with the smooth
non-elliptic vanishing property, the character coefficients `∫_G f · conj(χ_λ)` decay faster than
every power of `1 + ∑ |λ|`, assuming the Casimir shift and the polynomial bound for the torus
Schur functions. -/
theorem exists_character_decay (hcas : UnitaryCasimirShiftStatement ι n p)
    (hbd : TorusSchurDerivativeBoundStatement ι n)
    (μG : Measure G) [IsHaarMeasure μG] {f : G → ℂ} (hf : IsTestFunction ι n p f)
    (hv : HasSmoothNonEllipticCoeffVanishing ι n p μG f) (k : ℕ) :
    ∃ C : ℝ, ∀ lam : ι → Fin n → ℤ, (∀ i, Antitone (lam i)) →
      ‖∫ g, f g * starRingEnd ℂ (unitaryCharacter ι n p lam g) ∂μG‖ *
        (1 + ∑ i, ∑ a : Fin n, |(lam i a : ℝ)|) ^ k ≤ C := by
  obtain ⟨C₀, d, hC₀⟩ := hbd 0
  set m := d + k with hmdef
  obtain ⟨fm, hfm, hvm, hm⟩ := exists_casimir_iterate hcas μG hf hv m
  set C₁ : ℝ := max C₀ 0 with hC₁
  set A : ℝ := ∫ g, ‖fm g‖ ∂μG with hA
  set K : ℝ := 2 * (1 + (Fintype.card ι * n : ℝ)) with hK
  have hC₁0 : 0 ≤ C₁ := le_max_right _ _
  have hA0 : 0 ≤ A := integral_nonneg fun g => norm_nonneg _
  have hK0 : 0 ≤ K := by positivity
  have hfmc : Continuous fm := hfm.continuous
  have hfmi : Integrable fm μG := hfmc.integrable_of_hasCompactSupport hfm.1
  have hE : MeasurableSet {g : G | IsEllipticPoint ι n p g} := by
    have h : {g : G | IsEllipticPoint ι n p g} = charpolyCoeffs ι n p ⁻¹' ellipticCoeffs ι n := by
      ext g
      simp only [mem_ofPred_eq, mem_preimage, charpolyCoeffs_mem_ellipticCoeffs_iff]
    rw [h]
    exact (isClosed_ellipticCoeffs.preimage continuous_charpolyCoeffs).measurableSet
  have hreg : ∀ᵐ g ∂μG, IsRegularPoint ι n p g := by
    rw [ae_iff]
    exact measure_setOf_not_isRegularPoint μG
  refine ⟨K ^ m * (A * C₁), fun lam hlam => ?_⟩
  set S : ℝ := ∑ i, ∑ a : Fin n, |(lam i a : ℝ)| with hS
  set c : ℝ := unitaryCasimirEigenvalue lam with hc
  set β : ℂ := ∫ g, f g * starRingEnd ℂ (unitaryCharacter ι n p lam g) ∂μG with hβ
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => abs_nonneg _
  have hQ := sum_sq_le_unitaryCasimirEigenvalue hlam
  have hQ0 : 0 ≤ ∑ i, ∑ a : Fin n, (lam i a : ℝ) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => sq_nonneg _
  have hc0 : 0 ≤ c := hQ0.trans hQ
  -- the pointwise bound on the regular elliptic set
  have hpt : ∀ g : G, IsRegularPoint ι n p g → IsEllipticPoint ι n p g →
      ‖starRingEnd ℂ (unitaryCharacter ι n p lam g)‖ ≤ C₁ * (1 + S) ^ d := by
    intro g hg he
    obtain ⟨θ, hθ⟩ := exists_unitaryCharacter_eq_torusSchurValue hg he lam
    rw [Complex.norm_conj, hθ]
    have h := hC₀ lam hlam θ
    rw [norm_iteratedFDeriv_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  -- the bound on the coefficient of `fm`
  have hB : ‖∫ g, fm g * starRingEnd ℂ (unitaryCharacter ι n p lam g) ∂μG‖ ≤
      A * (C₁ * (1 + S) ^ d) := by
    have hrw : ∀ g : G, fm g * starRingEnd ℂ (unitaryCharacter ι n p lam g) =
        fm g * coeffCharacterConj lam (charpolyCoeffs ι n p g) := fun g => by
      rw [star_unitaryCharacter_eq]
    simp only [hrw]
    rw [integral_eq_setIntegral_elliptic μG hfmc hfm.1 hvm (contDiff_coeffCharacterConj lam)]
    simp only [← hrw]
    have hbd' : ∀ᵐ g ∂(μG.restrict {g : G | IsEllipticPoint ι n p g}),
        ‖fm g * starRingEnd ℂ (unitaryCharacter ι n p lam g)‖ ≤ ‖fm g‖ * (C₁ * (1 + S) ^ d) := by
      filter_upwards [ae_restrict_mem hE, ae_restrict_of_ae hreg] with g he hg
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hpt g hg he) (norm_nonneg _)
    refine (norm_integral_le_of_norm_le (hfmi.norm.mul_const _).integrableOn hbd').trans ?_
    rw [integral_mul_const, hA]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact setIntegral_le_integral hfmi.norm (Eventually.of_forall fun g => norm_nonneg _)
  rw [hm lam hlam, norm_mul, norm_pow] at hB
  have hnc : ‖(1 + (c : ℂ))‖ = 1 + c := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  rw [hnc] at hB
  -- comparison of `1 + S` with `1 + c`
  have hsq : (1 + S) ^ 2 ≤ K * (1 + c) :=
    (one_add_sum_abs_sq_le lam).trans (mul_le_mul_of_nonneg_left (by linarith) hK0)
  have hS1 : (1 : ℝ) ≤ 1 + S := by linarith
  have hpow : (1 + S) ^ (k + d) ≤ (1 + S) ^ (2 * m) := pow_le_pow_right₀ hS1 (by omega)
  have hKc : (1 + S) ^ (2 * m) ≤ K ^ m * (1 + c) ^ m := by
    rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hsq m
  have hpos : 0 < (1 + S) ^ d := by positivity
  have hβ0 : 0 ≤ ‖β‖ := norm_nonneg _
  refine le_of_mul_le_mul_right ?_ hpos
  calc ‖β‖ * (1 + S) ^ k * (1 + S) ^ d = ‖β‖ * (1 + S) ^ (k + d) := by rw [pow_add]; ring
    _ ≤ ‖β‖ * (K ^ m * (1 + c) ^ m) := mul_le_mul_of_nonneg_left (hpow.trans hKc) hβ0
    _ = K ^ m * ((1 + c) ^ m * ‖β‖) := by ring
    _ ≤ K ^ m * (A * (C₁ * (1 + S) ^ d)) := mul_le_mul_of_nonneg_left hB (by positivity)
    _ = K ^ m * (A * C₁) * (1 + S) ^ d := by ring

end

end Langlands.RealReductive

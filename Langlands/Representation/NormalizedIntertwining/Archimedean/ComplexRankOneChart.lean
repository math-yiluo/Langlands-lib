import Langlands.Representation.Archimedean.ComplexUnitaryCompactChart
import Langlands.Representation.Archimedean.UnitaryFinitePolynomial
import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexRankOneMoments

/-!
# Complex rank-one compact chart

See the companion Markdown file.
-/

noncomputable section

open MeasureTheory
open scoped Manifold ContDiff Matrix Matrix.Norms.Operator
open Langlands.GeneralLinear
open Langlands.Archimedean (complexStandardRep characterOfParams_weight unitChar)
open Langlands.Archimedean.ComplexBlock (KFs blockU res res_apply block_toUnits shift)
open Langlands.Archimedean.GLTwoKFinite (diag_mul_apply unitChar_of_norm_eq_one)
open Langlands.LocalFactor.Archimedean (ComplexCharacterData)
open Langlands.Archimedean.ComplexUnitary (chartCompact chartCompact_val chartNormSq
  chartRadius chartRadius_pos swapRadial)
open Langlands.Archimedean.UnitaryFinitePolynomial
  (coordValue exists_mvPolynomial_of_finiteDimensional_span exists_mvPolynomial_of_mem_kFiniteVectors)
open Langlands.NormalizedIntertwining.Archimedean.ComplexRankOneMoments

namespace Langlands.NormalizedIntertwining.Archimedean.ComplexRankOneChart

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

private abbrev Coordinate := (Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)

/-- Multiplication by the central matrix `-I` in `U(2)`. -/
def negateUnitary (k : Matrix.unitaryGroup (Fin 2) ℂ) : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨-(k : Matrix (Fin 2) (Fin 2) ℂ), Matrix.mem_unitaryGroup_iff.mpr (by
    rw [star_neg, neg_mul_neg]
    exact Matrix.mem_unitaryGroup_iff.mp k.property)⟩

@[simp]
theorem negateUnitary_val (k : Matrix.unitaryGroup (Fin 2) ℂ) :
    (negateUnitary k : Matrix (Fin 2) (Fin 2) ℂ) = -(k : Matrix (Fin 2) (Fin 2) ℂ) := rfl

private theorem coordValue_negate (k : Matrix.unitaryGroup (Fin 2) ℂ) (a : Coordinate) :
    coordValue (negateUnitary k) a = -coordValue k a := by
  cases a <;> simp [coordValue]

private theorem exists_coordinateNumerator (a : Coordinate) :
    ∃ (c : ℂ) (p q : ℕ), p + q ≤ 1 ∧ ∀ z : ℂ,
      coordValue (chartCompact z) a = c * z ^ p * (starRingEnd ℂ z) ^ q / (chartRadius z : ℂ) := by
  rcases a with ⟨i, j⟩ | ⟨i, j⟩ <;> fin_cases i <;> fin_cases j
  · refine ⟨1, 0, 1, by decide, fun z => ?_⟩
    simp [coordValue, chartCompact_val, Matrix.cons_val_zero]
  · refine ⟨-1, 0, 0, by decide, fun z => ?_⟩
    simp [coordValue, chartCompact_val, Matrix.cons_val_zero, Matrix.cons_val_one]
  · refine ⟨1, 0, 0, by decide, fun z => ?_⟩
    simp [coordValue, chartCompact_val, Matrix.cons_val_zero, Matrix.cons_val_one]
  · refine ⟨1, 1, 0, by decide, fun z => ?_⟩
    simp [coordValue, chartCompact_val, Matrix.cons_val_one]
  · refine ⟨1, 1, 0, by decide, fun z => ?_⟩
    simp [coordValue, chartCompact_val, Matrix.cons_val_zero]
  · refine ⟨-1, 0, 0, by decide, fun z => ?_⟩
    simp [coordValue, chartCompact_val, Matrix.cons_val_zero, Matrix.cons_val_one]
  · refine ⟨1, 0, 0, by decide, fun z => ?_⟩
    simp [coordValue, chartCompact_val, Matrix.cons_val_zero, Matrix.cons_val_one]
  · refine ⟨1, 0, 1, by decide, fun z => ?_⟩
    simp [coordValue, chartCompact_val, Matrix.cons_val_one]

private theorem swapRadial_div_pow (m : ℕ) (u z : ℂ) :
    swapRadial u z / (chartRadius z : ℂ) ^ m =
      ((chartNormSq z : ℝ) : ℂ) ^ chartExponent m u := by
  have hz : 0 < chartNormSq z := by unfold chartNormSq; positivity
  have hb : ((chartNormSq z : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz.ne'
  have hpow : (chartRadius z : ℂ) ^ m =
      ((chartNormSq z : ℝ) : ℂ) ^ ((m : ℂ) / 2) := by
    rw [← Complex.ofReal_pow, chartRadius, ← Real.rpow_natCast,
      ← Real.rpow_div_two_eq_sqrt _ hz.le, Complex.ofReal_cpow hz.le]
    push_cast
    rfl
  have hr : swapRadial u z = ((chartNormSq z : ℝ) : ℂ) ^ (-u - 1) := by
    rw [swapRadial, Complex.cpow_def_of_ne_zero hb, ← Complex.ofReal_log hz.le, mul_comm]
  rw [hpow, hr, div_eq_mul_inv, ← Complex.cpow_neg, ← Complex.cpow_add _ _ hb]
  congr 1

private theorem parity_projection (m parity : ℕ) (hparity : parity < 2) :
    (1 + (-1 : ℂ) ^ parity * (-1 : ℂ) ^ m) / 2 = if m % 2 = parity then 1 else 0 := by
  rw [neg_one_pow_eq_pow_mod_two m]
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;>
    interval_cases parity <;> norm_num [hm]

private theorem exists_chartExpansion (P : MvPolynomial Coordinate ℂ) (parity : ℕ)
    (hparity : parity < 2) (hP : ∀ z : ℂ,
      MvPolynomial.eval (coordValue (negateUnitary (chartCompact z))) P =
        (-1 : ℂ) ^ parity * MvPolynomial.eval (coordValue (chartCompact z)) P) :
    ∃ (terms : Finset (Coordinate →₀ ℕ)) (c : (Coordinate →₀ ℕ) → ℂ)
      (m p q : (Coordinate →₀ ℕ) → ℕ),
      (∀ i ∈ terms, p i + q i ≤ m i) ∧ (∀ i ∈ terms, m i % 2 = parity) ∧
      ∀ u z : ℂ, swapRadial u z * MvPolynomial.eval (coordValue (chartCompact z)) P =
        ∑ i ∈ terms, c i * monomial (p i) (q i) (chartExponent (m i) u) z := by
  classical
  choose c p q hpq hcoord using exists_coordinateNumerator
  let m (d : Coordinate →₀ ℕ) := ∑ a, d a
  let p' (d : Coordinate →₀ ℕ) := ∑ a, p a * d a
  let q' (d : Coordinate →₀ ℕ) := ∑ a, q a * d a
  let c' (d : Coordinate →₀ ℕ) := P.coeff d * ∏ a, c a ^ d a
  refine ⟨P.support.filter (fun d => m d % 2 = parity), c', m, p', q', ?_, ?_, ?_⟩
  · intro d _
    dsimp [p', q', m]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun a _ => by simpa [add_mul] using Nat.mul_le_mul_right (d a) (hpq a)
  · intro d hd
    exact (Finset.mem_filter.mp hd).2
  intro u z
  let A (d : Coordinate →₀ ℕ) := P.coeff d * ∏ a, coordValue (chartCompact z) a ^ d a
  have hneg :
      ∑ d ∈ P.support, (-1 : ℂ) ^ m d * A d = (-1 : ℂ) ^ parity * ∑ d ∈ P.support, A d := by
    have h := hP z
    simp only [MvPolynomial.eval_eq', coordValue_negate] at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro d _
    have hprod :
        (∏ a, (-coordValue (chartCompact z) a) ^ d a) =
          (-1 : ℂ) ^ m d * ∏ a, coordValue (chartCompact z) a ^ d a := by
      dsimp only [m]
      rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro a _
      rw [← mul_pow, neg_one_mul]
    rw [hprod]
    dsimp only [A]
    ring
  have hsum : ∑ d ∈ P.support, A d = ∑ d ∈ P.support.filter (fun d => m d % 2 = parity), A d := by
    rw [Finset.sum_filter]
    have hsign : (-1 : ℂ) ^ parity * (-1 : ℂ) ^ parity = 1 := by
      rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
    calc
      _ = ((∑ d ∈ P.support, A d) +
          (-1 : ℂ) ^ parity * ∑ d ∈ P.support, (-1 : ℂ) ^ m d * A d) / 2 := by
        rw [hneg, ← mul_assoc, hsign, one_mul]
        ring
      _ = _ := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro d _
        have he := parity_projection (m d) parity hparity
        by_cases hd : m d % 2 = parity
        · rw [ite_eq_left hd] at he ⊢
          linear_combination A d * he
        · rw [ite_eq_right hd] at he ⊢
          linear_combination A d * he
  rw [MvPolynomial.eval_eq', show (∑ d ∈ P.support, P.coeff d *
    ∏ a, coordValue (chartCompact z) a ^ d a) = ∑ d ∈ P.support, A d from rfl, hsum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  simp only [A, hcoord, div_pow, mul_pow, Finset.prod_div_distrib, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  rw [monomial, ← show chartNormSq z = 1 + ‖z‖ ^ 2 from rfl, ← swapRadial_div_pow]
  dsimp [m, p', q', c']
  simp_rw [← pow_mul, Finset.prod_pow_eq_pow_sum]
  ring

/-- A compact polynomial with prescribed sign under `-I` has a rank-one
chart integral with a common reciprocal Gamma regularizer. -/
theorem exists_differentiable_compactChartIntegral_of_polynomial
    (P : MvPolynomial ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) ℂ) (parity : ℕ)
    (hparity : parity < 2) (hP : ∀ z : ℂ,
      MvPolynomial.eval (coordValue (negateUnitary (chartCompact z))) P =
        (-1 : ℂ) ^ parity * MvPolynomial.eval (coordValue (chartCompact z)) P) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ u : ℂ, 0 < u.re →
      let integrand := fun z : ℂ =>
        swapRadial u z * MvPolynomial.eval (coordValue (chartCompact z)) P
      Integrable integrand ∧ F u = chartRegularizer parity u * ∫ z, integrand z := by
  obtain ⟨terms, c, m, p, q, hdeg, hpar, hchart⟩ := exists_chartExpansion P parity hparity hP
  obtain ⟨F, hF, hEq⟩ := exists_differentiable_chartIntegral terms c m p q parity hdeg hpar
  refine ⟨F, hF, fun u hu => ?_⟩
  simpa only [hchart] using hEq u hu

/-- Continuation of the regularized elementary complex integral of a
continuous compact finite vector with a fixed central sign. -/
theorem exists_differentiable_compactChartIntegral
    {φ : Matrix.unitaryGroup (Fin 2) ℂ → ℂ} (hφ : Continuous φ)
    (hfin : FiniteDimensional ℂ (Submodule.span ℂ
      (Set.range fun k : Matrix.unitaryGroup (Fin 2) ℂ => fun x => φ (x * k))))
    (parity : ℕ) (hparity : parity < 2) (hsign : ∀ z : ℂ,
      φ (negateUnitary (chartCompact z)) = (-1 : ℂ) ^ parity * φ (chartCompact z)) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ u : ℂ, 0 < u.re →
      let integrand := fun z : ℂ => swapRadial u z * φ (chartCompact z)
      Integrable integrand ∧ F u = chartRegularizer parity u * ∫ z, integrand z := by
  obtain ⟨P, hP⟩ := exists_mvPolynomial_of_finiteDimensional_span hφ hfin
  simp_rw [hP] at hsign ⊢
  exact exists_differentiable_compactChartIntegral_of_polynomial P parity hparity hsign

/-- The sign of a compact vector under the central element `-I` in the
two-dimensional block is `(-1)` to this power. -/
def weightParity (d e : ComplexCharacterData) : ℕ := ((d.weight + e.weight) % 2).toNat

private theorem weightParity_cast (d e : ComplexCharacterData) :
    (weightParity d e : ℤ) = (d.weight + e.weight) % 2 :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))

theorem weightParity_lt_two (d e : ComplexCharacterData) : weightParity d e < 2 := by
  have h := weightParity_cast d e
  have hb := Int.emod_lt_of_pos (d.weight + e.weight) (show (0 : ℤ) < 2 by decide)
  omega

/-- The product of the two inducing signs depends only on the sum of the weights modulo two. -/
theorem weightParity_sign (d e : ComplexCharacterData) :
    (-1 : ℂ) ^ d.weight * (-1 : ℂ) ^ e.weight = (-1 : ℂ) ^ weightParity d e := by
  have h : d.weight + e.weight = 2 * ((d.weight + e.weight) / 2) + (weightParity d e : ℤ) := by
    rw [weightParity_cast]
    omega
  rw [← zpow_add₀ (by norm_num), h, zpow_add₀ (by norm_num), zpow_mul]
  norm_num

/-- Negating the compact matrix is left multiplication by the scalar diagonal `−1`. -/
theorem negateUnitary_toUnits (k : Matrix.unitaryGroup (Fin 2) ℂ) :
    Unitary.toUnits (negateUnitary k) =
      Iwasawa.diagonalUnits (fun _ : Fin 2 => (-1 : ℂˣ)) * Unitary.toUnits k := by
  apply Units.ext
  rw [Units.val_mul, Iwasawa.diagonalUnits_val]
  change -(k : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal (fun _ => (-1 : ℂ)) * k.val
  have ha : Matrix.diagonal (fun (_ : Fin 2) => (-1 : ℂ)) = -1 := by
    simpa only [Matrix.diagonal_one] using (Matrix.diagonal_neg (fun (_ : Fin 2) => (1 : ℂ))).symm
  rw [ha, neg_mul, one_mul]

theorem eval_negateUnitary {d e : ComplexCharacterData} (v : KFs 2 [d, e])
    (k : Matrix.unitaryGroup (Fin 2) ℂ) :
    (v : Langlands.GeneralLinear 2 ℂ → ℂ) (Unitary.toUnits (negateUnitary k)) =
      (-1 : ℂ) ^ weightParity d e * (v : Langlands.GeneralLinear 2 ℂ → ℂ) (Unitary.toUnits k) := by
  rw [negateUnitary_toUnits, diag_mul_apply v.2.1]
  change unitChar d.weight (d.exponent + 1 / 2) (-1) *
    unitChar e.weight (e.exponent - 1 / 2) (-1) * _ = _
  rw [unitChar_of_norm_eq_one _ _ (by simp), unitChar_of_norm_eq_one _ _ (by simp), weightParity_sign]

/-- Continuation at a fixed compact evaluation in the standard module of a
pair of complex characters. -/
theorem exists_differentiable_standardChartIntegral {d e : ComplexCharacterData} (v : KFs 2 [d, e]) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ u : ℂ, 0 < u.re →
      let integrand := fun z : ℂ => swapRadial u z *
        (v : Langlands.GeneralLinear 2 ℂ → ℂ) (Unitary.toUnits (chartCompact z))
      Integrable integrand ∧ F u = chartRegularizer (weightParity d e) u * ∫ z, integrand z := by
  obtain ⟨P, hP⟩ := exists_mvPolynomial_of_mem_kFiniteVectors v.2.1.1.continuous v.2.2 1
  simp only [one_mul] at hP
  have hsign (z : ℂ) :
      MvPolynomial.eval (coordValue (negateUnitary (chartCompact z))) P =
        (-1 : ℂ) ^ weightParity d e * MvPolynomial.eval (coordValue (chartCompact z)) P := by
    rw [← hP, ← hP, eval_negateUnitary]
  simpa only [← hP] using exists_differentiable_compactChartIntegral_of_polynomial
    P (weightParity d e) (weightParity_lt_two d e) hsign

/-- The same regularizer works for each compact evaluation of an adjacent
complex chart in a principal series of any rank. -/
theorem exists_differentiable_adjacentChartIntegral {n : ℕ} {pre post : List ComplexCharacterData}
    {d e : ComplexCharacterData} (p : ℕ) (hp : p + 2 ≤ n) (hpre : pre.length = p)
    (v : KFs n (pre ++ d :: e :: post)) (k : Matrix.unitaryGroup (Fin n) ℂ) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ u : ℂ, 0 < u.re →
      let integrand := fun z : ℂ => swapRadial u z *
        (v : Langlands.GeneralLinear n ℂ → ℂ) (Unitary.toUnits (blockU p hp (chartCompact z) * k))
      Integrable integrand ∧ F u = chartRegularizer (weightParity d e) u * ∫ z, integrand z := by
  let w := complexStandardRep n (pre ++ d :: e :: post) k v
  obtain ⟨F, hF, hEval⟩ :=
    exists_differentiable_standardChartIntegral (res p hp pre post d e hpre w)
  have happ (x : Matrix.unitaryGroup (Fin 2) ℂ) :
      (res p hp pre post d e hpre w : Langlands.GeneralLinear 2 ℂ → ℂ) (Unitary.toUnits x) =
        (v : Langlands.GeneralLinear n ℂ → ℂ) (Unitary.toUnits (blockU p hp x * k)) := by
    rw [res_apply, block_toUnits]
    simp only [w, Langlands.Archimedean.principalSeriesRep_apply_coe,
      Langlands.Archimedean.TranslateFinite.rightTranslation_apply, map_mul]
  have hpar : weightParity (Langlands.Archimedean.ComplexBlock.twist (shift n p) d)
      (Langlands.Archimedean.ComplexBlock.twist (shift n p) e) = weightParity d e := rfl
  refine ⟨F, hF, fun u hu => ?_⟩
  simpa only [happ, hpar] using hEval u hu

/-- The elementary complex regularizer is nonzero at differences satisfying
the discrete-pair lattice condition. -/
theorem chartRegularizer_weightParity_ne_zero (d e : ComplexCharacterData) (u : ℂ)
    (hu : ∀ l : ℤ, u.re - ((d.weight : ℝ) + (e.weight : ℝ)) / 2 ≠ l) :
    chartRegularizer (weightParity d e) u ≠ 0 := by
  apply inv_ne_zero
  apply Complex.Gamma_ne_zero
  intro n hn
  have he := congrArg Complex.re hn
  simp at he
  let a := (d.weight + e.weight) / 2
  have ha : d.weight + e.weight = 2 * a + (weightParity d e : ℤ) := by
    rw [weightParity_cast]
    dsimp only [a]
    omega
  have ha' : (d.weight : ℝ) + (e.weight : ℝ) = 2 * (a : ℝ) + (weightParity d e : ℝ) := by
    exact_mod_cast ha
  apply hu (-(n : ℤ) - a - (weightParity d e : ℤ))
  push_cast
  linarith

end Langlands.NormalizedIntertwining.Archimedean.ComplexRankOneChart

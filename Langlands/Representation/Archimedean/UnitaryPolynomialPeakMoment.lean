import Langlands.Representation.Archimedean.UnitaryFinitePolynomial
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Local concentration of unitary polynomial peaks -/

noncomputable section

open MeasureTheory Set Matrix
open scoped ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean.UnitaryPolynomialPeak

local notation "U" n:max => Matrix.unitaryGroup (Fin n) ℂ
local notation "M" n:max => Matrix (Fin n) (Fin n) ℂ

variable {n : ℕ}

/-- Squared Frobenius distance between two unitary matrices. -/
def distSq (x y : U n) : ℝ :=
  (Matrix.trace (star (x.val - y.val) * (x.val - y.val))).re

theorem distSq_eq_sum (x y : U n) :
    distSq x y = ∑ j : Fin n, ∑ i : Fin n, ‖(x.val - y.val) i j‖ ^ 2 := by
  simp only [distSq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply,
    Complex.re_sum, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.sq_norm, Complex.normSq_apply, neg_mul, sub_neg_eq_add]

theorem distSq_nonneg (x y : U n) : 0 ≤ distSq x y := by
  rw [distSq_eq_sum]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem distSq_mul_left (g x y : U n) : distSq (g * x) (g * y) = distSq x y := by
  let A := x.val - y.val
  change (Matrix.trace (star (g.val * x.val - g.val * y.val) *
    (g.val * x.val - g.val * y.val))).re = (Matrix.trace (star A * A)).re
  rw [← mul_sub]
  change (Matrix.trace (star (g.val * A) * (g.val * A))).re = (Matrix.trace (star A * A)).re
  rw [star_mul, mul_assoc, ← mul_assoc (star g.val), Unitary.star_mul_self_of_mem g.prop, one_mul]

theorem continuous_distSq_one : Continuous (fun x : U n => distSq x 1) := by
  simp only [distSq_eq_sum, Matrix.sub_apply]
  exact continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun i _ =>
    ((continuous_subtype_val.matrix_elem i j).sub continuous_const).norm.pow 2

theorem trace_star_re (A : M n) : (Matrix.trace (star A)).re = (Matrix.trace A).re := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.star_apply, Complex.re_sum,
    Complex.star_def, Complex.conj_re]

theorem distSq_one_eq_trace (x : U n) :
    distSq x 1 = 2 * ((n : ℝ) - (Matrix.trace x.val).re) := by
  simp only [distSq, OneMemClass.coe_one, star_sub, star_one, sub_mul, mul_sub,
    Unitary.star_mul_self_of_mem x.prop, mul_one, one_mul, Matrix.trace_sub, Matrix.trace_one,
    Fintype.card_fin, Complex.sub_re, Complex.natCast_re, trace_star_re]
  ring

private def gridCoord (m : ℕ) (u : ℝ) (hu : |u| ≤ 1) : Fin (2 * m + 1) :=
  ⟨⌊(m : ℝ) * (u + 1)⌋₊, by
    apply Nat.lt_succ_of_le
    apply Nat.floor_le_of_le
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left (abs_le.mp hu).2 (Nat.cast_nonneg m : 0 ≤ (m : ℝ))]⟩

private theorem abs_sub_le_of_gridCoord_eq (m : ℕ) (hm : 0 < m)
    {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) (he : gridCoord m u hu = gridCoord m v hv) :
    |u - v| ≤ 1 / (m : ℝ) := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  let a := (m : ℝ) * (u + 1)
  let b := (m : ℝ) * (v + 1)
  have ha : 0 ≤ a := mul_nonneg hmR.le (by linarith [(abs_le.mp hu).1])
  have hb : 0 ≤ b := mul_nonneg hmR.le (by linarith [(abs_le.mp hv).1])
  have hfloor : ⌊a⌋₊ = ⌊b⌋₊ := congrArg Fin.val he
  have ha₁ := Nat.floor_le ha
  have hb₁ := Nat.floor_le hb
  have ha₂ := Nat.lt_floor_add_one a
  have hb₂ := Nat.lt_floor_add_one b
  rw [hfloor] at ha₁ ha₂
  have hdiff : |(m : ℝ) * (u - v)| ≤ 1 := by
    rw [abs_le]
    constructor <;> dsimp [a, b] at ha₁ ha₂ hb₁ hb₂ <;> linarith only [ha₁, ha₂, hb₁, hb₂]
  rw [abs_mul, abs_of_pos hmR, mul_comm] at hdiff
  exact (le_div_iff₀ hmR).mpr hdiff

private def gridIndex (m : ℕ) (x : U n) : Bool → Fin n → Fin n → Fin (2 * m + 1)
  | false, i, j => gridCoord m (x.val i j).re
    ((Complex.abs_re_le_norm _).trans (entry_norm_bound_of_unitary x.prop i j))
  | true, i, j => gridCoord m (x.val i j).im
    ((Complex.abs_im_le_norm _).trans (entry_norm_bound_of_unitary x.prop i j))

private theorem distSq_le_of_gridIndex_eq (m : ℕ) (hm : 0 < m)
    {x y : U n} (h : gridIndex m x = gridIndex m y) :
    distSq x y ≤ ((2 * (n : ℝ)) / m) ^ 2 := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  rw [distSq_eq_sum]
  calc
    _ ≤ ∑ _ : Fin n, ∑ _ : Fin n, 2 * (1 / (m : ℝ)) ^ 2 := by
      refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
      have hentry (z : U n) : ‖z.val i j‖ ≤ 1 := entry_norm_bound_of_unitary z.prop i j
      have hRe : |(x.val i j).re - (y.val i j).re| ≤ 1 / (m : ℝ) :=
        abs_sub_le_of_gridCoord_eq m hm ((Complex.abs_re_le_norm _).trans (hentry x))
          ((Complex.abs_re_le_norm _).trans (hentry y)) (congrArg (fun q => q false i j) h)
      have hIm : |(x.val i j).im - (y.val i j).im| ≤ 1 / (m : ℝ) :=
        abs_sub_le_of_gridCoord_eq m hm ((Complex.abs_im_le_norm _).trans (hentry x))
          ((Complex.abs_im_le_norm _).trans (hentry y)) (congrArg (fun q => q true i j) h)
      rw [Complex.sq_norm, Complex.normSq_apply, Matrix.sub_apply, Complex.sub_re, Complex.sub_im,
        ← sq, ← sq, two_mul]
      apply add_le_add
      · exact sq_le_sq.mpr (hRe.trans_eq (abs_of_nonneg (by positivity)).symm)
      · exact sq_le_sq.mpr (hIm.trans_eq (abs_of_nonneg (by positivity)).symm)
    _ = 2 * ((n : ℝ) / m) ^ 2 := by simp only [Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ _ := by
      rw [show (2 * (n : ℝ) / m) ^ 2 = 4 * ((n : ℝ) / m) ^ 2 by ring]
      linarith [sq_nonneg ((n : ℝ) / m)]

/-- Normalized Haar mass of a ball at the identity has a polynomial lower bound. -/
theorem unitaryHaarSmallBall (n : ℕ) [MeasurableSpace (U n)] [MeasurableMul (U n)]
    (μ : Measure (U n)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (m : ℕ) (hm : 0 < m) :
    1 / ((2 * m + 1 : ℕ) : ℝ) ^ (n * n * 2) ≤
      μ.real {x : U n | distSq x 1 ≤ ((2 * (n : ℝ)) / m) ^ 2} := by
  classical
  let Q := Bool → Fin n → Fin n → Fin (2 * m + 1)
  let B : Set (U n) := {x | distSq x 1 ≤ ((2 * (n : ℝ)) / m) ^ 2}
  let g (q : Q) : U n := if h : ∃ x, gridIndex m x = q then h.choose else 1
  let W (q : Q) : Set (U n) := (fun x => (g q)⁻¹ * x) ⁻¹' B
  have hcover : (univ : Set (U n)) ⊆ ⋃ q, W q := by
    intro x _
    let q : Q := gridIndex m x
    have hg : gridIndex m (g q) = q := by
      have h : ∃ y, gridIndex m y = q := ⟨x, rfl⟩
      dsimp only [g]
      rw [dite_eq_left h]
      exact h.choose_spec
    refine mem_iUnion.mpr ⟨q, ?_⟩
    change distSq ((g q)⁻¹ * x) 1 ≤ _
    have hdist := distSq_mul_left (g q) ((g q)⁻¹ * x) 1
    rw [mul_inv_cancel_left, mul_one] at hdist
    rw [← hdist]
    exact distSq_le_of_gridIndex_eq m hm hg.symm
  have hcount : Fintype.card Q = (2 * m + 1) ^ (n * n * 2) := by
    simp only [Q, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, ← pow_mul]
  have hbound : (1 : ℝ≥0∞) ≤ ((2 * m + 1 : ℕ) : ℝ≥0∞) ^ (n * n * 2) * μ B := by
    calc
      1 = μ (univ : Set (U n)) := measure_univ.symm
      _ ≤ μ (⋃ q, W q) := measure_mono hcover
      _ ≤ ∑ q, μ (W q) := measure_iUnion_fintype_le μ W
      _ = _ := by
        simp only [W, measure_preimage_mul, Finset.sum_const, Finset.card_univ, hcount,
          nsmul_eq_mul, Nat.cast_pow]
  have hreal := ENNReal.toReal_mono (by finiteness) hbound
  rw [ENNReal.toReal_one, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast] at hreal
  change 1 / ((2 * m + 1 : ℕ) : ℝ) ^ (n * n * 2) ≤ (μ B).toReal
  exact (div_le_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using hreal)

/-- A degree-one polynomial peak on unitary matrices with value one at the identity. -/
def polynomialPeak (B : ℝ) (x : U n) : ℝ := 1 - distSq x 1 / (2 * B)

theorem continuous_polynomialPeak (B : ℝ) : Continuous (polynomialPeak (n := n) B) :=
  continuous_const.sub (continuous_distSq_one.div_const _)

/-- Compactness supplies a parameter for which the polynomial peak is everywhere positive. -/
theorem exists_polynomialPeak_parameter (n : ℕ) :
    ∃ B : ℝ, 0 < B ∧ (2 * (n : ℝ)) ^ 2 ≤ B ∧ ∀ x : U n, distSq x 1 ≤ B := by
  obtain ⟨b, hb⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_distSq_one (n := n)).continuousOn
  refine ⟨max 1 (max ((2 * (n : ℝ)) ^ 2) b), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    (le_max_left _ _).trans (le_max_right _ _), fun x => ?_⟩
  exact (le_abs_self _).trans ((hb x (mem_univ x)).trans
    ((le_max_right _ _).trans (le_max_right _ _)))

private theorem gaussian_absorbs_polynomial {c t : ℝ} (hc : 0 < c) (ht : 1 ≤ t) (d : ℕ) :
    (2 * t ^ 4 + 1) ^ d * Real.exp (-(c * t ^ 2)) * t ≤
      3 ^ d * ((2 * d + 1).factorial : ℝ) / c ^ (2 * d + 1) := by
  let q := 2 * d + 1
  have ht₀ : 0 ≤ t := zero_le_one.trans ht
  have hq : 4 * d + 2 = 2 * q := by dsimp [q]; omega
  have hfac : 0 < (q.factorial : ℝ) := by positivity
  have hp := (div_le_iff₀ hfac).mp (Real.pow_div_factorial_le_exp (x := c * t ^ 2) (by positivity) q)
  rw [mul_pow, ← pow_mul, ← hq] at hp
  have hexp : t ^ (4 * d + 2) * Real.exp (-(c * t ^ 2)) ≤ (q.factorial : ℝ) / c ^ q := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [Real.exp_neg]
    calc
      _ = (c ^ q * t ^ (4 * d + 2)) / Real.exp (c * t ^ 2) := by rw [div_eq_mul_inv]; ring
      _ ≤ _ := (div_le_iff₀ (Real.exp_pos _)).mpr (by simpa only [mul_comm] using hp)
  have hpoly : (2 * t ^ 4 + 1) ^ d ≤ 3 ^ d * t ^ (4 * d) := by
    rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [one_le_pow₀ ht (n := 4)]) _
  have hts : t ≤ t ^ 2 := by nlinarith
  calc
    _ ≤ (3 ^ d * t ^ (4 * d)) * Real.exp (-(c * t ^ 2)) * t ^ 2 := by gcongr
    _ = 3 ^ d * (t ^ (4 * d + 2) * Real.exp (-(c * t ^ 2))) := by rw [pow_add]; ring
    _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hexp (by positivity)

/-- For an allowable peak parameter, the normalized Haar first moment of the polynomial
peak of degree `t^4` decays at least as fast as `1/t`. -/
def UnitaryPolynomialPeakMomentStatement : Prop :=
  ∀ (n : ℕ) [MeasurableSpace (U n)] [BorelSpace (U n)] [MeasurableMul (U n)]
    (μ : Measure (U n)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (B : ℝ), 0 < n → 0 < B → (2 * (n : ℝ)) ^ 2 ≤ B → (∀ x : U n, distSq x 1 ≤ B) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℕ, 0 < t →
      let Z := ∫ x : U n, polynomialPeak B x ^ (t ^ 4) ∂μ
      0 < Z ∧
        (∫ x : U n, Real.sqrt (distSq x 1) * polynomialPeak B x ^ (t ^ 4) ∂μ) / Z ≤ C / t

/-- A small Haar ball supplies the normalizing mass. The complementary region has a
pointwise Gaussian bound on the peak. -/
theorem unitaryPolynomialPeakMoment : UnitaryPolynomialPeakMomentStatement := by
  intro n _ _ _ μ _ _ B hn hB hdim hmax
  let d := n * n * 2
  let c : ℝ := (2 * (n : ℝ)) ^ 2 / (2 * B)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hc : 0 < c := by dsimp [c]; positivity
  let C₀ := (3 : ℝ) ^ d * ((2 * d + 1).factorial : ℝ) / c ^ (2 * d + 1)
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  refine ⟨(2 * (n : ℝ)) + 2 * Real.sqrt B * C₀, by positivity, ?_⟩
  intro t ht
  let s := t ^ 4
  let f (x : U n) := polynomialPeak B x ^ s
  let Z := ∫ x, f x ∂μ
  let Q := ((2 * s + 1 : ℕ) : ℝ) ^ d
  let T := Real.exp (-(c * (t : ℝ) ^ 2))
  let S : Set (U n) := {x | distSq x 1 ≤ ((2 * (n : ℝ)) / s) ^ 2}
  let J (x : U n) := Real.sqrt (distSq x 1) * f x
  have htR : 0 < (t : ℝ) := by exact_mod_cast ht
  have ht₁ : 1 ≤ (t : ℝ) := by exact_mod_cast ht
  have hs : 0 < s := pow_pos ht _
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
  have hs₁ : 1 ≤ (s : ℝ) := by exact_mod_cast hs
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hpeak (x : U n) : (1 / 2 : ℝ) ≤ polynomialPeak B x := by
    have hh : distSq x 1 / (2 * B) ≤ 1 / 2 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith [hmax x])
    unfold polynomialPeak
    linarith
  have hf₀ (x : U n) : 0 ≤ f x := pow_nonneg (by linarith [hpeak x]) _
  have hfcont : Continuous f := (continuous_polynomialPeak B).pow s
  have hfi : Integrable f μ := hfcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hJi : Integrable J μ :=
    (continuous_distSq_one.sqrt.mul hfcont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hS : MeasurableSet S := (isClosed_le continuous_distSq_one continuous_const).measurableSet
  have hSlower (x : U n) (hx : x ∈ S) : (1 / 2 : ℝ) ≤ f x := by
    change distSq x 1 ≤ ((2 * (n : ℝ)) / s) ^ 2 at hx
    have hh : (s : ℝ) * (distSq x 1 / (2 * B)) ≤ 1 / 2 := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (by positivity)).mpr
      calc
        (s : ℝ) * distSq x 1 ≤ (s : ℝ) * ((2 * (n : ℝ)) / s) ^ 2 :=
          mul_le_mul_of_nonneg_left hx hsR.le
        _ = (2 * (n : ℝ)) ^ 2 / s := by field_simp
        _ ≤ (2 * (n : ℝ)) ^ 2 := div_le_self (by positivity) hs₁
        _ ≤ B := hdim
        _ = 1 / 2 * (2 * B) := by ring
    have hBern := one_add_mul_sub_le_pow (a := polynomialPeak B x) (by linarith [hpeak x]) s
    have hp : polynomialPeak B x - 1 = -(distSq x 1 / (2 * B)) := by
      unfold polynomialPeak
      ring
    rw [hp] at hBern
    exact (by linarith : (1 / 2 : ℝ) ≤ 1 + (s : ℝ) * -(distSq x 1 / (2 * B))).trans hBern
  have hM : 1 / Q ≤ μ.real S := unitaryHaarSmallBall n μ s hs
  have hZ₀ : 1 / (2 * Q) ≤ Z := by
    calc
      _ = (1 / 2 : ℝ) * (1 / Q) := by field_simp
      _ ≤ (1 / 2 : ℝ) * μ.real S := by gcongr
      _ = ∫ _ in S, (1 / 2 : ℝ) ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in S, f x ∂μ :=
        setIntegral_mono_on (integrable_const _).integrableOn hfi.integrableOn hS hSlower
      _ ≤ Z := setIntegral_le_integral hfi (Filter.Eventually.of_forall hf₀)
  have hZ : 0 < Z := (by positivity : 0 < 1 / (2 * Q)).trans_le hZ₀
  have hmass : 1 ≤ 2 * Q * Z := by
    rw [mul_comm (2 * Q)]
    exact (div_le_iff₀ (by positivity)).mp hZ₀
  have hFar (x : U n) (hx : ((2 * (n : ℝ)) / t) ^ 2 ≤ distSq x 1) : f x ≤ T := by
    have hbase : polynomialPeak B x ≤ Real.exp (-(distSq x 1 / (2 * B))) := by
      simpa only [polynomialPeak, sub_eq_add_neg, add_comm] using
        Real.add_one_le_exp (-(distSq x 1 / (2 * B)))
    calc
      f x ≤ Real.exp (-(distSq x 1 / (2 * B))) ^ s :=
        pow_le_pow_left₀ (by linarith [hpeak x]) hbase _
      _ = Real.exp (-((s : ℝ) * distSq x 1 / (2 * B))) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      _ ≤ T := by
        apply Real.exp_le_exp.mpr
        apply neg_le_neg
        calc
          c * (t : ℝ) ^ 2 = (s : ℝ) * (((2 * (n : ℝ)) / t) ^ 2) / (2 * B) := by
            dsimp only [c, s]
            rw [Nat.cast_pow]
            field_simp
          _ ≤ (s : ℝ) * distSq x 1 / (2 * B) := by gcongr
  have hJ (x : U n) : J x ≤ ((2 * (n : ℝ)) / t) * f x + Real.sqrt B * T := by
    by_cases hx : distSq x 1 ≤ ((2 * (n : ℝ)) / t) ^ 2
    · have hsqrt : Real.sqrt (distSq x 1) ≤ (2 * (n : ℝ)) / t := by
        apply (Real.sqrt_le_iff).2
        exact ⟨by positivity, hx⟩
      exact (mul_le_mul_of_nonneg_right hsqrt (hf₀ x)).trans (le_add_of_nonneg_right (by
        dsimp [T]
        positivity))
    · exact (mul_le_mul (Real.sqrt_le_sqrt (hmax x)) (hFar x (le_of_not_ge hx))
        (hf₀ x) (Real.sqrt_nonneg B)).trans
        (le_add_of_nonneg_left (mul_nonneg (by positivity) (hf₀ x)))
  have hnum : (∫ x, J x ∂μ) ≤ ((2 * (n : ℝ)) / t) * Z + Real.sqrt B * T := by
    have hi : Integrable (fun x => ((2 * (n : ℝ)) / t) * f x) μ := hfi.const_mul _
    calc
      _ ≤ ∫ x : U n, ((2 * (n : ℝ)) / t) * f x + Real.sqrt B * T ∂μ :=
        integral_mono hJi (hi.add (integrable_const _)) hJ
      _ = _ := by rw [integral_add hi (integrable_const _), integral_const_mul, integral_const,
        probReal_univ, one_smul]
  have hQtail : Q * T ≤ C₀ / t := by
    apply (le_div_iff₀ htR).mpr
    simpa only [Q, T, C₀, s, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      using gaussian_absorbs_polynomial hc ht₁ d
  have htail : Real.sqrt B * T ≤ (2 * Real.sqrt B * C₀ / t) * Z := by
    calc
      _ ≤ (2 * Q * Z) * (Real.sqrt B * T) := le_mul_of_one_le_left (by
        dsimp [T]
        positivity) hmass
      _ = 2 * Real.sqrt B * Z * (Q * T) := by ring
      _ ≤ 2 * Real.sqrt B * Z * (C₀ / t) := by gcongr
      _ = _ := by ring
  change 0 < Z ∧ (∫ x, J x ∂μ) / Z ≤ ((2 * (n : ℝ)) + 2 * Real.sqrt B * C₀) / t
  refine ⟨hZ, (div_le_iff₀ hZ).mpr (hnum.trans ?_)⟩
  rw [add_div, add_mul]
  exact add_le_add le_rfl htail

end Langlands.Archimedean.UnitaryPolynomialPeak

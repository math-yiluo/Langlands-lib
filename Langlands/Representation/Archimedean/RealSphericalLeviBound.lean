import Langlands.Representation.Archimedean.RealLeviParabolicIntegration
import Langlands.Representation.Archimedean.RealLeviChartIntegrable
import Langlands.Representation.Archimedean.RealLeviLimit
import Langlands.Representation.Archimedean.RealJacquetMatrixCoefficient

/-! # Spherical integral bounds along a positive Levi ray -/

noncomputable section

open MeasureTheory Matrix Langlands.GeneralLinear Langlands.LocalFactor.Archimedean
open scoped Matrix.Norms.Operator Manifold ContDiff

namespace Langlands.Archimedean

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open RealLeviChart RealLeviLimit RealInducedStandardBound RealPrincipalSeriesDuality
  MaximalParabolicIntegration MatrixCoefficientAnalytic RealJacquetCoefficient
open PartialJacquet JacquetLimit GramFormula

attribute [local instance] measurableSpaceK
local instance borelSpaceK_leviBound (n : ℕ) : BorelSpace (unitaryCompact ℝ n) := ⟨rfl⟩
attribute [local instance] RealBlockLimit.secondCountableTopology_unitaryCompact

/-- The exponent of the positive scaling of the spherical function with parameter `-t`. -/
def realLeviSphericalExponent {c : ℕ} (sz : Fin c → ℕ) (t : ℕ → ℝ) : ℝ :=
  ∑ p : Fin (∑ j, sz j), (cls sz p : ℝ) *
    (-t p + (((∑ j, sz j : ℕ) : ℝ) - 1) / 2 - (p : ℕ))

namespace RealSphericalLeviBound

variable {c : ℕ} {sz : Fin c → ℕ}

local notation "Nₛ" => (∑ j, sz j)
local notation "Gₛ" => Langlands.GeneralLinear Nₛ ℝ

private theorem expFun_on_compact (n : ℕ) (e : ℕ → ℝ)
    {g : Langlands.GeneralLinear n ℝ} (hg : g ∈ unitaryCompact ℝ n) : expFun n e g = 1 := by
  simpa only [one_mul, expFun_one] using expFun_mul n e 1 hg

private theorem expFun_eq_norm (n : ℕ) (e : ℕ → ℝ) (g : Langlands.GeneralLinear n ℝ) :
    expFun n e g = (‖expFun n e g‖ : ℂ) := by
  obtain ⟨a, v, k, hk, hg⟩ := exists_diagonalUnits_mul_upperUnipotent_mul_unitaryCompact g
  rw [hg, (expFun_mem n e).2, expFun_on_compact n e hk, mul_one,
    norm_principalSeriesCharacter (isSignedPower_absChar e),
    principalSeriesCharacter_eq (fun l => (e l : ℂ)) (absChar_eq e),
    principalSeriesCharacter_absChar_sign, mul_one, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [Complex.ofReal_cpow (abs_nonneg _)]
  congr 1
  simp only [shiftedExponent, Complex.ofReal_re, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_ofNat, Complex.ofReal_one]
  ring

private theorem char_norm_scale (t : ℕ → ℝ) {s : ℝ} (hs : 0 < s) :
    ‖principalSeriesCharacter ℝ Nₛ (absChar (fun l => -t l))
        (fun p => Units.mk0 (scaleVec sz s p) (scaleVec_pos sz hs p).ne')‖ =
      s ^ realLeviSphericalExponent sz t := by
  rw [norm_principalSeriesCharacter (isSignedPower_absChar _), realLeviSphericalExponent,
    Real.rpow_sum_of_pos hs]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [Units.val_mk0, abs_of_pos (scaleVec_pos sz hs l), scaleVec, ← Real.rpow_natCast,
    ← Real.rpow_mul hs.le, Complex.ofReal_re]

/-- The bound with no loss when the exponents drop strictly across every Levi break. -/
theorem exists_bound_of_strict (t : ℕ → ℝ)
    (hanti : ∀ p q : Fin Nₛ, p ≤ q → t q ≤ t p)
    (hstrict : ∀ p q : Fin Nₛ, cls sz p < cls sz q → t q < t p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s : ℝ} (hs : 0 < s), 1 ≤ s →
      ∫ κ : unitaryCompact ℝ Nₛ, ‖expFun Nₛ (fun l => -t l) (κ.1 * scaleGL sz hs)‖ ∂haarK Nₛ ≤
        C * s ^ realLeviSphericalExponent sz t := by
  obtain ⟨A, hA, hchart⟩ := realLeviParabolicIntegration c sz
  let B := gramBound (sz := sz) fun l => gammaExp t l
  have hBi : Integrable B := by
    apply realLeviChartIntegrable c sz
    · intro l hl
      refine gammaExp_le t hl (hanti ⟨(l : ℕ) - 1, by omega⟩ l ?_)
      exact Fin.mk_le_mk.mpr (Nat.sub_le _ _)
    · intro k l hkl hcls
      have hk : (k : ℕ) = (l : ℕ) - 1 := by omega
      refine gammaExp_lt t (by omega) ?_
      rw [← hk]
      exact hstrict k l hcls
  have hB₀ : 0 ≤ ∫ X, B X := integral_nonneg (gramBound_nonneg _)
  refine ⟨A * ∫ X, B X, mul_nonneg hA.le hB₀, fun {s} hs hs₁ => ?_⟩
  let d := scaleGL sz hs
  let u := expFun Nₛ (fun l => -t l)
  let h := expFun Nₛ t
  let F : Gₛ → ℂ := fun x => u (x * d) * h x
  have hu := expFun_mem Nₛ (fun l => -t l)
  have hh := expFun_mem Nₛ t
  have hdual : dualChar (absChar t) = absChar (fun l => -t l) := by
    funext l x
    simp only [dualChar, absChar, Complex.ofReal_neg, Complex.cpow_neg]
  rw [← hdual] at hu
  have hud := rightTranslation_mem_principalSeries (dualChar (absChar t)) hu d
  have hFs : ContMDiff (matrixModel ℝ Nₛ) 𝓘(ℝ, ℂ) ∞ F := contMDiff_mul_fun hud.1 hh.1
  have hF : IsModulusCovariant F := by
    intro a v x
    simp only [F, u, h, mul_assoc _ x d]
    rw [hu.2 a v (x * d), hh.2 a v x,
      ← principalSeriesCharacter_dual_mul (isSignedPower_absChar t)]
    ring
  obtain ⟨hI, hInt⟩ := hchart F hFs hF
  have hnorm (κ : ∀ j, unitaryCompact ℝ (sz j)) (X : Coord sz → ℝ) :
      ‖F (lowerGL sz X * bdK sz κ)‖ ≤ s ^ realLeviSphericalExponent sz t * B X := by
    have hκ := bdK_mem_blockOrth (sz := sz) κ
    have hk := mem_unitaryCompact_of_mem_blockOrth hκ
    have hid : lowerGL sz X * bdK sz κ * d =
        d * (lowerGL sz (scaleCoord sz s X) * bdK sz κ) := by
      rw [mul_assoc, mul_scaleGL hκ hs, ← mul_assoc, lowerGL_mul_scaleGL sz hs, mul_assoc]
    have hud' : ∀ y, u (d * y) = principalSeriesCharacter ℝ Nₛ (absChar (fun l => -t l))
        (fun p => Units.mk0 (scaleVec sz s p) (scaleVec_pos sz hs p).ne') * u y := fun y => by
      have hcov := (expFun_mem Nₛ (fun l => -t l)).2
        (fun p => Units.mk0 (scaleVec sz s p) (scaleVec_pos sz hs p).ne') 1 y
      simpa only [Subgroup.coe_one, mul_one, d, scaleGL] using hcov
    simp only [F, hid, hud', norm_mul]
    rw [char_norm_scale (sz := sz) t hs, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hs.le _)
    apply le_trans _ (gramBound_mul_le t hs₁ X)
    exact mul_le_mul
      (norm_expFun_le _ _ hk _ (fun l _ => by ring))
      (norm_expFun_le _ _ hk _ (fun _ _ => rfl)) (norm_nonneg _) (gramBound_nonneg _ _)
  have hinner (κ : ∀ j, unitaryCompact ℝ (sz j)) :
      ‖∫ X : Coord sz → ℝ, F (lowerGL sz X * bdK sz κ)‖ ≤
        s ^ realLeviSphericalExponent sz t * ∫ X, B X := by
    rw [← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans ?_
    exact integral_mono (hI κ).norm (hBi.const_mul _) (hnorm κ)
  have hK : (∫ κ : unitaryCompact ℝ Nₛ, F κ.1 ∂haarK Nₛ) =
      Complex.ofReal (∫ κ : unitaryCompact ℝ Nₛ, ‖u (κ.1 * d)‖ ∂haarK Nₛ) := by
    rw [← integral_complex_ofReal]
    apply integral_congr_ae (ae_of_all _ fun κ => ?_)
    change u (κ.1 * d) * h κ.1 = _
    rw [show h κ.1 = 1 from expFun_on_compact Nₛ t κ.2, mul_one]
    exact expFun_eq_norm Nₛ (fun l => -t l) _
  have hnonneg : 0 ≤ ∫ κ : unitaryCompact ℝ Nₛ, ‖u (κ.1 * d)‖ ∂haarK Nₛ :=
    integral_nonneg fun _ => norm_nonneg _
  have hbound := norm_integral_le_of_norm_le_const
    (μ := Measure.pi fun j => haarK (sz j)) (ae_of_all _ hinner)
  rw [probReal_univ, mul_one] at hbound
  calc ∫ κ : unitaryCompact ℝ Nₛ, ‖u (κ.1 * d)‖ ∂haarK Nₛ
      = ‖∫ κ : unitaryCompact ℝ Nₛ, F κ.1 ∂haarK Nₛ‖ := by
        rw [hK, Complex.norm_real, Real.norm_of_nonneg hnonneg]
    _ ≤ A * (s ^ realLeviSphericalExponent sz t * ∫ X, B X) := by
      rw [hInt, norm_mul, Complex.norm_real, Real.norm_of_nonneg hA.le]
      exact mul_le_mul_of_nonneg_left hbound hA.le
    _ = (A * ∫ X, B X) * s ^ realLeviSphericalExponent sz t := by ring

private theorem scaleGL_eq_expDiagonal {s : ℝ} (hs : 0 < s) :
    scaleGL sz hs = expDiagonal (fun p => (cls sz p : ℝ)) (Real.log s) := by
  apply Units.ext
  rw [scaleGL_val, expDiagonal_val]
  congr 1
  funext p
  rw [scaleVec, ← Real.rpow_natCast, Real.rpow_def_of_pos hs]

private theorem norm_expFun_diagonal_Iwasawa (e : ℕ → ℝ) (a : Fin Nₛ → ℝˣ)
    (v : upperUnipotent Nₛ ℝ) {k : Gₛ} (hk : k ∈ unitaryCompact ℝ Nₛ) :
    ‖expFun Nₛ e (Iwasawa.diagonalUnits a * (v : Gₛ) * k)‖ =
      Real.exp (∑ p : Fin Nₛ, Real.log |(a p : ℝ)| *
        (e p + (((Nₛ : ℕ) : ℝ) - 1) / 2 - (p : ℕ))) := by
  rw [(expFun_mem Nₛ e).2 a v k, expFun_on_compact Nₛ e hk, mul_one,
    norm_principalSeriesCharacter (isSignedPower_absChar e), Real.exp_sum]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [Complex.ofReal_re, Real.rpow_def_of_pos (abs_pos.mpr (a p).ne_zero)]

/-- Perturbing the negative parameter by `δ p` changes the compact integrand by
at most an explicit constant times a power of the scale. -/
private theorem expFun_norm_le_perturbed (t : ℕ → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    {s : ℝ} (hs : 0 < s) (hs₁ : 1 ≤ s) (k : unitaryCompact ℝ Nₛ) :
    ‖expFun Nₛ (fun l => -t l) (k.1 * scaleGL sz hs)‖ ≤
      (Real.exp (δ * (∑ p : Fin Nₛ, (p : ℝ)) * Nₛ * Real.log (↑(Nₛ : ℕ) : ℝ)) *
        s ^ (δ * (∑ p : Fin Nₛ, (p : ℝ)) * Nₛ * (2 * ∑ p : Fin Nₛ, (cls sz p : ℝ)))) *
      ‖expFun Nₛ (fun l => -(t l - δ * l)) (k.1 * scaleGL sz hs)‖ := by
  let H : Fin Nₛ → ℝ := fun p => cls sz p
  let L := ∑ p, H p
  let S := ∑ p : Fin Nₛ, (p : ℝ)
  let D := expDiagonal H (Real.log s)
  have hd : scaleGL sz hs = D := scaleGL_eq_expDiagonal hs
  obtain ⟨a, v, j, hj, hj'⟩ := exists_diagonalUnits_mul_upperUnipotent_mul_unitaryCompact (k.1 * D)
  have hL : (∑ p, |H p|) = L := by
    refine Finset.sum_congr rfl fun p _ => ?_
    exact abs_of_nonneg (Nat.cast_nonneg _)
  have hlog (p : Fin Nₛ) : |Real.log (|(a p : ℝ)|)| ≤ Nₛ * (Real.log (↑(Nₛ : ℕ) : ℝ) + 2 * Real.log s * L) := by
    rw [← hL]
    refine abs_log_le_of_bounds (h := H) (fun l => abs_pos.mpr (a l).ne_zero) (Real.log_nonneg hs₁)
      (fun l => ?_) ?_ p
    · rw [sq_abs, ← trace_unitary_mul_expDiagonal k.2 H (Real.log s),
        show k.1 * expDiagonal H (Real.log s) = _ from hj']
      exact sq_le_trace_of_iwasawa a v hj l
    · rw [abs_prod_eq_abs_det_of_iwasawa a v hj, ← hj']
      exact abs_det_unitary_mul_expDiagonal k.2 H (Real.log s)
  rw [hd, hj', norm_expFun_diagonal_Iwasawa _ a v hj,
    norm_expFun_diagonal_Iwasawa _ a v hj, Real.rpow_def_of_pos hs, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsum : (∑ p : Fin Nₛ, -(Real.log |(a p : ℝ)|) * (δ * p)) ≤
      δ * S * Nₛ * (Real.log (↑(Nₛ : ℕ) : ℝ) + 2 * Real.log s * L) := by
    let M := Nₛ * (Real.log (↑(Nₛ : ℕ) : ℝ) + 2 * Real.log s * L)
    have hterm (p : Fin Nₛ) : -(Real.log |(a p : ℝ)|) * (δ * p) ≤ M * (δ * p) :=
      mul_le_mul_of_nonneg_right ((neg_le_abs _).trans (hlog p)) (mul_nonneg hδ (Nat.cast_nonneg _))
    calc
      (∑ p : Fin Nₛ, -(Real.log |(a p : ℝ)|) * (δ * p))
          ≤ ∑ p : Fin Nₛ, M * (δ * p) := Finset.sum_le_sum fun p _ => hterm p
      _ = _ := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        unfold M
        ring
  have hdiff : (∑ p : Fin Nₛ, Real.log |(a p : ℝ)| *
      (-t p + (((Nₛ : ℕ) : ℝ) - 1) / 2 - (p : ℕ))) =
      (∑ p : Fin Nₛ, Real.log |(a p : ℝ)| *
        (-(t p - δ * p) + (((Nₛ : ℕ) : ℝ) - 1) / 2 - (p : ℕ))) +
      ∑ p : Fin Nₛ, -(Real.log |(a p : ℝ)|) * (δ * p) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [hdiff]
  change _ ≤ δ * S * Nₛ * Real.log (↑(Nₛ : ℕ) : ℝ) + Real.log s * (δ * S * Nₛ * (2 * L)) + _
  linarith only [hsum]

/-- The spherical upper bound with any positive loss in the power, for an arbitrary
weakly decreasing list of position parameters. -/
def RealSphericalLeviBoundStatement : Prop :=
  ∀ (c : ℕ) (sz : Fin c → ℕ) (t : ℕ → ℝ),
    (∀ p q : Fin (∑ j, sz j), p ≤ q → t q ≤ t p) →
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ {s : ℝ} (hs : 0 < s), 1 ≤ s →
      ∫ κ : unitaryCompact ℝ (∑ j, sz j),
        ‖expFun (∑ j, sz j) (fun l => -t l) (κ.1 * scaleGL sz hs)‖ ∂haarK (∑ j, sz j) ≤
        C * s ^ (realLeviSphericalExponent sz t + ε)

theorem realSphericalLeviBound : RealSphericalLeviBoundStatement := by
  intro c sz t hanti ε hε
  let N := ∑ j, sz j
  let L := ∑ p : Fin N, (cls sz p : ℝ)
  let S := ∑ p : Fin N, (p : ℝ)
  let R := ∑ p : Fin N, (cls sz p : ℝ) * (p : ℝ)
  let A := S * (N : ℝ) * (2 * L)
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg hS (Nat.cast_nonneg _)) (mul_nonneg (by norm_num) hL)
  let δ := ε / (1 + A + R)
  have hden : 0 < 1 + A + R := by linarith
  have hδ : 0 < δ := div_pos hε hden
  let t' := fun l : ℕ => t l - δ * l
  have hanti' (p q : Fin N) (hpq : p ≤ q) : t' q ≤ t' p :=
    sub_le_sub (hanti p q hpq) (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hpq) hδ.le)
  have hstrict' (p q : Fin N) (hpq : cls sz p < cls sz q) : t' q < t' p := by
    have h := lt_of_cls_lt sz hpq
    have hmul : δ * (p : ℝ) < δ * (q : ℝ) := mul_lt_mul_of_pos_left (Nat.cast_lt.mpr h) hδ
    dsimp only [t']
    linarith only [hanti p q h.le, hmul]
  obtain ⟨C, hC, hC'⟩ := exists_bound_of_strict t' hanti' hstrict'
  let P := Real.exp (δ * S * N * Real.log N)
  refine ⟨P * C, mul_nonneg (Real.exp_nonneg _) hC, fun {s} hs hs₁ => ?_⟩
  let U (e : ℕ → ℝ) (k : unitaryCompact ℝ N) := ‖expFun N (fun l => -e l) (k.1 * scaleGL sz hs)‖
  have hU (e : ℕ → ℝ) : Integrable (U e) (haarK N) :=
    (integrable_of_continuous (n := N) ((contMDiff_expFun N (fun l => -e l)).continuous.comp
      (continuous_subtype_val.mul (continuous_const (y := scaleGL sz hs))))).norm
  have hmono := integral_mono (hU t) ((hU t').const_mul (P * s ^ (δ * A))) (fun k => by
    have h := expFun_norm_le_perturbed (sz := sz) t hδ.le hs hs₁ k
    have heq : δ * S * N * (2 * L) = δ * A := by unfold A; ring
    change U t k ≤ (P * s ^ (δ * S * N * (2 * L))) * U t' k at h
    simpa only [heq] using h)
  rw [integral_const_mul] at hmono
  have hweight : realLeviSphericalExponent sz t' = realLeviSphericalExponent sz t + δ * R := by
    unfold realLeviSphericalExponent R
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by dsimp [t']; ring
  have hloss : δ * A + δ * R ≤ ε := by
    have h : δ * (1 + A + R) = ε := div_mul_cancel₀ _ hden.ne'
    nlinarith only [h, hδ]
  calc (∫ k, U t k ∂haarK N) ≤ (P * s ^ (δ * A)) * (∫ k, U t' k ∂haarK N) := hmono
    _ ≤ (P * s ^ (δ * A)) * (C * s ^ realLeviSphericalExponent sz t') :=
      mul_le_mul_of_nonneg_left (hC' hs hs₁) (mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg hs.le _))
    _ = (P * C) * s ^ (realLeviSphericalExponent sz t + (δ * A + δ * R)) := by
      simp only [hweight, Real.rpow_add hs]
      ring
    _ ≤ (P * C) * s ^ (realLeviSphericalExponent sz t + ε) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hs₁ (by linarith only [hloss]))
        (mul_nonneg (Real.exp_nonneg _) hC)

end RealSphericalLeviBound

end Langlands.Archimedean

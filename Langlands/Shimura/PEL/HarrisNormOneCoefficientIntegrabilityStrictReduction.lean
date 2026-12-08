import Langlands.BaseChange.WeylDiscriminantTopology
import Langlands.Shimura.PEL.HarrisNonEllipticDeformation
import Langlands.Shimura.PEL.HarrisNormOneDiscreteSeriesCoefficientReduction
import Langlands.Shimura.PEL.HarrisNormOneRegularCharacterLocalIntegrability
import Langlands.Shimura.PEL.HarrisNormOneDiscreteSeriesHeightDecay

/-! # Absolute coefficient-character integrability using strict coefficient decay -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => normOne σ

/-- The absolute Weyl discriminant in the placewise complex matrix realizations. -/
def harrisAbsoluteWeylDiscriminant (g : G) : ℝ :=
  ∏ τ : E →+* ℝ, ‖Langlands.BaseChange.weylDiscriminant (pointMatrixUnitAt D C g τ)‖

/-- The squared Hilbert–Schmidt norm of the matrix at the distinguished real place. -/
def harrisNormOneSquaredHeight (g : G₁) : ℝ :=
  ∑ i, ∑ j, ‖pointMatrices D C g.val C.distinguished i j‖ ^ 2

/-- The squared Hilbert–Schmidt height of a norm-one similitude is at least one. -/
theorem one_le_harrisNormOneSquaredHeight (g : G₁) : 1 ≤ harrisNormOneSquaredHeight D C g := by
  classical
  let τ := C.distinguished
  let X := pointMatrices D C g.val τ
  let e (i : Fin n) : ℂ := if i.val < n - 1 then 1 else -1
  let J := Matrix.diagonal e
  let a : ℝ := multiplier σ g.val
  let i : Fin n := ⟨0, Nat.zero_lt_of_lt D.rank_gt_one⟩
  have he (j : Fin n) : ‖e j‖ = 1 := by
    change ‖if j.val < n - 1 then (1 : ℂ) else -1‖ = 1
    split <;> simp
  have hJ : J * J = 1 := signatureMatrix_sq n (n - 1)
  have hsim : X * (J * star X * J) = a • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    have h := congrArg (fun M : (E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ => M τ)
      (pointMatrices_similitude D C g.val)
    simp only [Algebra.algebraMap_eq_smul_one, Pi.mul_apply, Pi.smul_apply, Pi.one_apply] at h
    change X * signatureAdjoint n (if τ = τ then n - 1 else n) X = a • 1 at h
    rw [ite_eq_left rfl] at h
    exact h
  have hrowMatrix : X * (J * star X) = a • J := by
    calc
      X * (J * star X) = X * (J * star X) * (J * J) := by rw [hJ, mul_one]
      _ = (X * (J * star X * J)) * J := by simp only [mul_assoc]
      _ = a • J := by rw [hsim, smul_mul_assoc, one_mul]
  have hrow : (∑ j, X i j * (e j * conj (X i j))) = a • e i := by
    have hij := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i i) hrowMatrix
    rw [Matrix.mul_apply] at hij
    simpa only [J, Matrix.diagonal_mul, Matrix.diagonal_apply_eq,
      Matrix.star_apply, Matrix.smul_apply, starRingEnd_apply] using hij
  have hnormr : ‖a • e i‖ = 1 := by
    rw [norm_smul, he, mul_one, Real.norm_eq_abs]
    exact abs_multiplier_normOne D g
  calc
    1 = ‖∑ j, X i j * (e j * conj (X i j))‖ := by rw [hrow, hnormr]
    _ ≤ ∑ j, ‖X i j * (e j * conj (X i j))‖ := norm_sum_le _ _
    _ = ∑ j, ‖X i j‖ ^ 2 := by simp only [norm_mul, he, one_mul, RCLike.norm_conj, pow_two]
    _ ≤ harrisNormOneSquaredHeight D C g := by
      change (∑ j, ‖X i j‖ ^ 2) ≤ ∑ k, ∑ j, ‖X k j‖ ^ 2
      exact Finset.single_le_sum (f := fun k => ∑ j, ‖X k j‖ ^ 2)
        (fun k _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ i)

/-- A regular tempered character multiplied by the square root of the absolute Weyl
discriminant grows at most polynomially in the logarithmic height. -/
def HarrisNormOneTemperedCharacterGrowthStatement : Prop :=
  ∀ (χ : Subgroup.center G →* ℂˣ) (μ : Measure G₁), IsHaarMeasure μ →
  ∀ (P : RealRepresentation.{u,v,w,h} D C) (Θ : G → ℂ),
    P.IsTempered μ → HasCentralCharacter σ P.linearAction χ⁻¹ →
    P.IsRegularCharacterFunction μ χ Θ →
    ∃ (s M : ℝ), 0 < M ∧ ∀ g : G₁,
      Real.sqrt (harrisAbsoluteWeylDiscriminant D C g.val) * ‖Θ g.val‖ ≤
        M * (1 + Real.log (harrisNormOneSquaredHeight D C g)) ^ s

/-- Every positive excess over the threshold exponent gives an integrable
inverse-discriminant weight on the Harris norm-one slice. -/
def HarrisNormOneExcessWeightedWeylDiscriminantIntegrabilityStatement : Prop :=
  ∀ (μ : Measure G₁), IsHaarMeasure μ →
  ∀ η : ℝ, 0 < η →
    (∫⁻ g : G₁, ENNReal.ofReal
      (harrisNormOneSquaredHeight D C g ^ (-(((n : ℝ) - 1 + η) / 2))) /
      ENNReal.ofReal (Real.sqrt (harrisAbsoluteWeylDiscriminant D C g.val)) ∂μ) < ∞

private theorem one_add_log_rpow_le_height (s ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ H : ℝ, 1 ≤ H → (1 + Real.log H) ^ s ≤ K * H ^ ε := by
  obtain ⟨m, hm⟩ := exists_nat_ge s
  let c := (m.factorial : ℝ) / ε ^ m
  have hc : 0 < c := div_pos (by exact_mod_cast Nat.factorial_pos m) (pow_pos hε _)
  refine ⟨c * Real.exp ε, mul_pos hc (Real.exp_pos _), fun H hH => ?_⟩
  let L := 1 + Real.log H
  have hL : 1 ≤ L := by dsimp [L]; linarith [Real.log_nonneg hH]
  have hp := Real.pow_div_factorial_le_exp (ε * L) (mul_nonneg hε.le (zero_le_one.trans hL)) m
  have heq : L ^ m = c * ((ε * L) ^ m / (m.factorial : ℝ)) := by
    rw [mul_pow]
    have hf : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
    dsimp [c]
    field_simp [hf, hε.ne']
  calc
    L ^ s ≤ L ^ m := by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hL hm
    _ ≤ c * Real.exp (ε * L) := by rw [heq]; exact mul_le_mul_of_nonneg_left hp hc.le
    _ = _ := by
      rw [show ε * L = ε + Real.log H * ε by dsimp [L]; ring, Real.exp_add, ← mul_assoc,
        ← Real.rpow_def_of_pos (zero_lt_one.trans_le hH)]

/-- Strict pointwise coefficient decay, the excess height discriminant
estimate, and the character growth bound give the absolute pairing. -/
def HarrisNormOneCoefficientIntegrabilityStrictReductionStatement : Prop :=
  HarrisNormOneExcessWeightedWeylDiscriminantIntegrabilityStatement D C →
    HarrisNormOneTemperedCharacterGrowthStatement.{u,v,w,h} D C →
    HarrisNormOneCoefficientTemperedIntegrabilityStatement.{u,v,w,h} D C

set_option backward.isDefEq.respectTransparency false in
theorem harrisNormOneCoefficientIntegrabilityStrictReduction :
    HarrisNormOneCoefficientIntegrabilityStrictReductionStatement.{u,v,w,h} D C := by
  intro hweyl hgrowth χ μ hμ P₀ x d hP₀ hP₀χ hnorm b P Θ hP hPχ hΘ
  let _ : Module.Finite ℚ A := D.finite_rat
  let _ : SecondCountableTopology G₁ := secondCountableTopology_normOne σ
  obtain ⟨η, hη, hcoeff⟩ :=
    harrisNormOneDiscreteSeriesHeightDecay D C χ⁻¹ μ hμ P₀ hP₀ hP₀χ
  obtain ⟨B, hB, hbound⟩ := hcoeff x x
  obtain ⟨s, M, hM, hgrowth'⟩ := hgrowth χ μ hμ P Θ hP hPχ hΘ
  obtain ⟨K, hK, hlog⟩ := one_add_log_rpow_le_height s (η / 4) (by linarith)
  let H (g : G₁) := harrisNormOneSquaredHeight D C g
  let δ (g : G₁) := Real.sqrt (harrisAbsoluteWeylDiscriminant D C g.val)
  let a := -(((n : ℝ) - 1 + η) / 2)
  let a' := -(((n : ℝ) - 1 + η / 2) / 2)
  let c := d * B * (M * K)
  let X := (x : P₀.Space)
  have hd : 0 < d := hnorm.2.1
  have hc : 0 < c := mul_pos (mul_pos hd hB) (mul_pos hM hK)
  have hH (g : G₁) : 1 ≤ H g := one_le_harrisNormOneSquaredHeight D C g
  have hpos (g : G₁) : 0 < H g := zero_lt_one.trans_le (hH g)
  have hweight := hweyl μ hμ (η / 2) (by linarith)
  have hb (g : G₁) : ‖b g‖ = d * ‖⟪X, P₀.action g.val X⟫_ℂ‖ := by
    have hinv : conj ⟪X, P₀.action g.val⁻¹ X⟫_ℂ = ⟪X, P₀.action g.val X⟫_ℂ := by
      rw [inner_conj_symm, ← hP₀.1 g (P₀.action g.val⁻¹ X) X,
        ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
    have heq : ‖⟪X, P₀.action g.val⁻¹ X⟫_ℂ‖ = ‖⟪X, P₀.action g.val X⟫_ℂ‖ := by
      simpa only [RCLike.norm_conj] using congrArg norm hinv
    change ‖(d : ℂ) * ⟪X, P₀.action g.val⁻¹ X⟫_ℂ‖ = _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd, heq]
  have hmajorant (g : G₁) : ‖b g * Θ g.val‖ * δ g ≤ c * H g ^ a' := by
    have hg : δ g * ‖Θ g.val‖ ≤ (M * K) * H g ^ (η / 4) := by
      exact (hgrowth' g).trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hlog (H g) (hH g)) hM.le)
    calc
      ‖b g * Θ g.val‖ * δ g = (d * ‖⟪X, P₀.action g.val X⟫_ℂ‖) * (δ g * ‖Θ g.val‖) := by
        rw [norm_mul, hb]
        ring
      _ ≤ (d * (B * H g ^ a)) * ((M * K) * H g ^ (η / 4)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hbound g) hd.le) hg
          (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
          (mul_nonneg hd.le (mul_nonneg hB.le (Real.rpow_nonneg (hpos g).le _)))
      _ = c * (H g ^ a * H g ^ (η / 4)) := by dsimp [c]; ring
      _ = c * H g ^ a' := by
        rw [← Real.rpow_add (hpos g), show a + η / 4 = a' by dsimp [a, a']; ring]
  have hbcont : Continuous b := by
    change Continuous (fun g : G₁ => (d : ℂ) * ⟪X, P₀.action g.val⁻¹ X⟫_ℂ)
    exact continuous_const.mul (continuous_const.inner (P₀.continuous_action.comp
      ((continuous_inv.comp continuous_subtype_val).prodMk continuous_const)))
  have hΘmeas : AEStronglyMeasurable (fun g : G₁ => Θ g.val) μ :=
    (harrisNormOneRegularCharacterLocallyIntegrable D C χ μ P Θ hPχ hΘ).aestronglyMeasurable
  refine ⟨hbcont.aestronglyMeasurable.mul hΘmeas, hasFiniteIntegral_iff_enorm.mpr ?_⟩
  have hle (g : G₁) :
      ‖b g * Θ g.val‖ₑ ≤ ENNReal.ofReal c *
        (ENNReal.ofReal (H g ^ a') / ENNReal.ofReal (δ g)) := by
    rw [← ofReal_norm, ← mul_div_assoc, ← ENNReal.ofReal_mul hc.le]
    apply (ENNReal.le_div_iff_mul_le
      (Or.inr (ENNReal.ofReal_ne_zero_iff.mpr (mul_pos hc (Real.rpow_pos_of_pos (hpos g) _))))
      (Or.inl ENNReal.ofReal_ne_top)).mpr
    rw [← ENNReal.ofReal_mul (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hmajorant g)
  refine (lintegral_mono hle).trans_lt ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hweight

end Langlands.Shimura.KottwitzReal

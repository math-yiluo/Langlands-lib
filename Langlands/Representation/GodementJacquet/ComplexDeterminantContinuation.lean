import Langlands.Global.RankinSelberg.ComplexSquareZetaConvergence
import Langlands.Global.RankinSelberg.ComplexSquareZetaNormalization
import Langlands.Representation.Archimedean.ComplexStandardDeterminantTwist
import Langlands.Representation.GodementJacquet.ComplexMatrixHaar

/-!
# Entire normalization of the complex determinant distribution

For a fixed Schwartz test on square complex matrices, the determinant
distribution with an integral angular weight has an entire continuation
after multiplication by the consecutive reciprocal Tate Gamma factors.
-/

noncomputable section

open MeasureTheory
open scoped Matrix.Norms.Operator NNReal SchwartzMap

namespace Langlands.GodementJacquet

open Langlands.Archimedean Langlands.Archimedean.ComplexDeterminantTwist
open Langlands.Archimedean.ComplexMaximalParabolicIntegration (normSqC)
open Langlands.Global.RankinSelbergGlobal
open Langlands.Global.RankinSelbergGlobal.ComplexGodement (normPower)
open Langlands.Global.RankinSelbergGlobal.ComplexSquareZeta
open Langlands.Global.RankinSelbergGlobal.ComplexTateProduct
open Langlands.LocalFactor.Archimedean Langlands.RankinSelberg.GLDeterminantDensity

local instance determinantGLMeasurable (n : ℕ) :
    MeasurableSpace (Langlands.GeneralLinear n ℂ) := borel _
local instance determinantGLBorel (n : ℕ) :
    BorelSpace (Langlands.GeneralLinear n ℂ) := ⟨rfl⟩

variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "Gₙ" => Langlands.GeneralLinear n ℂ

/-- The additive matrix kernel with weight
`(det X / ‖det X‖)^m ‖det X‖^(2z)` on invertible matrices. -/
def complexDeterminantKernel (Φ : 𝓢(Mat, ℂ)) (m : ℤ) (z : ℂ) (X : Mat) : ℂ :=
  Φ X * additiveWeight m (z + 1) X.det

/-- The complex determinant distribution on a fixed Schwartz test is entire
after multiplication by the reciprocal Gamma factors with shifts `1, …, n`. -/
def ComplexDeterminantContinuationStatement : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (μ : Measure (Matrix (Fin n) (Fin n) ℂ)) [μ.IsAddHaarMeasure]
    (Φ : 𝓢(Matrix (Fin n) (Fin n) ℂ, ℂ)) (m : ℤ),
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ ∀ z, 0 < z.re →
      Integrable (complexDeterminantKernel Φ m z) μ ∧
      H z = (∏ j : Fin n, gammaNormalizer m (z + ((j : ℕ) : ℂ) + 1)) *
        ∫ X, complexDeterminantKernel Φ m z X ∂μ

private def angularDeterminant (m : ℤ) : Gₙ → ℂ :=
  detCharacter (characterOfParams m 0).character

private def angularDeterminantData (m : ℤ) (j : Fin n) : ComplexCharacterData :=
  characterOfParams m (((j : ℕ) : ℂ) - ((n : ℂ) - 1) / 2)

private theorem angularDeterminantData_weight (m : ℤ) (j : Fin n) :
    (angularDeterminantData m j).weight = m := rfl

private theorem angularDeterminant_mem_standard (m : ℤ) :
    angularDeterminant (n := n) m ∈
      complexStandardModule n (List.ofFn (angularDeterminantData (n := n) m)) := by
  refine ⟨contMDiff_detCharacter _, fun a u g => ?_⟩
  rw [angularDeterminant, detCharacter_borel, principalSeriesCharacter_ofFn]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [angularDeterminantData, characterOfParams_weight, characterOfParams_exponent]
  rw [show 2 * (((j : ℕ) : ℂ) - ((n : ℂ) - 1) / 2) + ((n : ℂ) - 1) - 2 * ((j : ℕ) : ℂ) =
    2 * (0 : ℂ) by ring]
  rfl

private theorem angularDeterminant_apply (m : ℤ) (g : Gₙ) :
    angularDeterminant m g = (g.val.det / (‖g.val.det‖ : ℂ)) ^ m := by
  simp only [angularDeterminant, detCharacter, (characterOfParams m 0).character_eq,
    characterOfParams_weight, characterOfParams_exponent, mul_zero, Complex.cpow_zero,
    mul_one, Matrix.GeneralLinearGroup.val_det_apply]

private def squareParameter (n : ℕ) (z : ℂ) : ℂ := z + ((n : ℂ) + 1) / 2

private theorem squareParameter_exponent (m : ℤ) (j : Fin n) (z : ℂ) :
    squareParameter n z + (angularDeterminantData m j).exponent = z + ((j : ℕ) : ℂ) + 1 := by
  simp only [squareParameter, angularDeterminantData, characterOfParams_exponent]
  ring

private theorem squareParameter_weight (n : ℕ) (z : ℂ) :
    squareParameter n z + ((n : ℂ) - 1) / 2 = z + (n : ℂ) := by
  unfold squareParameter
  ring

private theorem zetaKernel_angularDeterminant (Φ : 𝓢(Mat, ℂ)) (m : ℤ) (z : ℂ) (g : Gₙ) :
    zetaKernel Φ (angularDeterminant m) (squareParameter n z) g =
      complexDeterminantKernel Φ m (z + n) g.val := by
  rw [zetaKernel, angularDeterminant_apply, squareParameter_weight]
  have hp : normSqC (g.val.det) ^ (z + (n : ℂ)) =
      (‖g.val.det‖ : ℂ) ^ (2 * (z + (n : ℂ))) := by
    simpa only [normSqC, Real.rpow_two, Complex.ofReal_ofNat] using
      (Complex.cpow_mul_ofReal_nonneg (norm_nonneg g.val.det) (2 : ℝ) (z + (n : ℂ))).symm
  change Φ g.val * (g.val.det / (‖g.val.det‖ : ℂ)) ^ m * normSqC g.val.det ^ (z + (n : ℂ)) = _
  rw [hp]
  rw [complexDeterminantKernel, additiveWeight, ite_eq_right g.det_ne_zero,
    show 2 * (z + (n : ℂ) + 1) - 2 = 2 * (z + (n : ℂ)) by ring, mul_assoc]

private theorem matrixWeight_smul_determinantKernel (Φ : 𝓢(Mat, ℂ)) (m : ℤ) (z : ℂ)
    {X : Mat} (hX : X.det ≠ 0) :
    matrixWeight n complexAbsHom X • complexDeterminantKernel Φ m (z + n) X =
      complexDeterminantKernel Φ m z X := by
  have hw : ((matrixWeight n complexAbsHom X : ℝ) : ℂ) =
      (‖X.det‖ : ℂ) ^ (-(2 * (n : ℂ))) := by
    rw [matrixWeight, NNReal.coe_pow, NNReal.coe_inv, coe_complexAbsHom, Complex.ofReal_pow,
      Complex.ofReal_inv, Complex.ofReal_pow, inv_pow, ← pow_mul, ← Complex.cpow_natCast,
      Complex.cpow_neg, Nat.cast_mul, Nat.cast_ofNat]
  simp only [NNReal.smul_def, Complex.real_smul, hw, complexDeterminantKernel, additiveWeight,
    ite_eq_right hX]
  have hd : (‖X.det‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hX)
  rw [mul_left_comm, mul_left_comm ((‖X.det‖ : ℂ) ^ _) _, ← Complex.cpow_add _ _ hd]
  congr 3
  ring

private theorem integral_zetaKernel_angularDeterminant (μ : Measure Mat) [μ.IsAddHaarMeasure]
    (Φ : 𝓢(Mat, ℂ)) (m : ℤ) (z : ℂ)
    (hI : Integrable (zetaKernel Φ (angularDeterminant m) (squareParameter n z))
      (complexMatrixHaar n μ)) :
    Integrable (complexDeterminantKernel Φ m z) μ ∧
    (∫ g, zetaKernel Φ (angularDeterminant m) (squareParameter n z) g ∂complexMatrixHaar n μ) =
      ∫ X, complexDeterminantKernel Φ m z X ∂μ := by
  let A := complexDeterminantKernel Φ m (z + n)
  have he := (Langlands.RankinSelberg.isOpenEmbedding_generalLinear_val (K := ℂ) n).measurableEmbedding
  have hA : zetaKernel Φ (angularDeterminant m) (squareParameter n z) = A ∘ Units.val :=
    funext (zetaKernel_angularDeterminant Φ m z)
  rw [hA] at hI ⊢
  rw [← he.integrable_map_iff, complexMatrixHaar_map] at hI
  have hw : Measurable (matrixWeight n complexAbsHom) :=
    measurable_matrixWeight n complexAbsHom continuous_complexAbsHom
  have hAμ := (integrable_withDensity_iff_integrable_smul hw).mp hI
  have hAE : (fun X => matrixWeight n complexAbsHom X • A X) =ᵐ[μ]
      complexDeterminantKernel Φ m z :=
    (ae_complex_det_ne_zero n μ).mono fun _ hX => matrixWeight_smul_determinantKernel Φ m z hX
  refine ⟨hAμ.congr hAE, ?_⟩
  change (∫ g : Gₙ, A g.val ∂complexMatrixHaar n μ) = _
  rw [← he.integral_map A, complexMatrixHaar_map, integral_withDensity_eq_integral_smul hw]
  exact integral_congr_ae hAE

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 850000 in
theorem complexDeterminantContinuation : ComplexDeterminantContinuationStatement := by
  intro n hn μ _ Φ m
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let ν := complexMatrixHaar (r + 1) μ
  let : ν.IsHaarMeasure := complexMatrixHaar_isHaar _ _
  let K := unitaryCompact ℂ (r + 1)
  let : CompactSpace K := ComplexDuality.compactSpace_unitaryCompact _
  let κ : Measure K := Measure.haarMeasure ⊤
  let : κ.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure _
  let : IsFiniteMeasure κ := inferInstance
  obtain ⟨E, hE⟩ := complexTateProductEntireFamily r
  obtain ⟨c, _, hN⟩ := complexSquareZetaNormalization ν κ 1 E hE
  let ds := angularDeterminantData (n := r + 1) m
  let f := angularDeterminant (n := r + 1) m
  have hf : f ∈ complexStandardModule (r + 1) (List.ofFn ds) := angularDeterminant_mem_standard m
  let S := squareParameter (r + 1)
  have hSd : Differentiable ℂ S := differentiable_id.add_const _
  obtain ⟨hd, hvalue⟩ := hN ds Φ f hf
  refine ⟨_, hd.comp hSd, fun z hz => ?_⟩
  have hbound (g : Langlands.GeneralLinear (r + 1) ℂ) :
      ‖f g‖ ≤ (1 : ℝ) * complexMatrixHeight g ^ (0 : ℕ) := by
    have hne := g.det_ne_zero
    simpa only [f, angularDeterminant_apply, norm_zpow, norm_div, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hne),
      one_zpow, pow_zero, mul_one] using (le_refl (1 : ℝ))
  have hI : Integrable (zetaKernel Φ f (S z)) ν :=
    integrable_zetaKernel_of_height_bound ν Φ hf.1.continuous hbound (S z) (by
      change ((r + 1 : ℕ) : ℝ) + (0 : ℕ) ≤ (squareParameter (r + 1) z + _).re
      rw [squareParameter_weight, Complex.add_re, Complex.natCast_re]
      simpa only [Nat.cast_zero, add_zero, le_add_iff_nonneg_left] using hz.le)
  have hpos (j : Fin (r + 1)) : 0 < (S z + (ds j).exponent).re := by
    change 0 < (squareParameter (r + 1) z + (angularDeterminantData m j).exponent).re
    rw [squareParameter_exponent, Complex.add_re, Complex.add_re, Complex.natCast_re, Complex.one_re]
    have hj : 0 ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  obtain ⟨hadditive, hIntegral⟩ := integral_zetaKernel_angularDeterminant μ Φ m z hI
  refine ⟨hadditive, ?_⟩
  have hInt : (∫ g, zetaKernel Φ f (S z) g ∂ν) =
      ∫ X, complexDeterminantKernel Φ m z X ∂μ := hIntegral
  simpa only [Function.comp_apply, hInt, denominator_complexLFactor_ofFn, S, ds,
    squareParameter_exponent, angularDeterminantData_weight] using hvalue (S z) hI hpos

end Langlands.GodementJacquet

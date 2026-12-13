import Langlands.Covering.KazhdanPatterson.KPUnitarySatakeExpansion
import Langlands.LocalField.LocalFieldArithmetic

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory Langlands.Automorphic Langlands.BaseChange Langlands.Correspondence
open Langlands.Unramified _root_.Polynomial
open scoped ComplexConjugate

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{0} p)

/-- A common scale for the first Hecke scalar on the unitary spectrum and
for the trigonometric expression on the continuous lines. -/
def kpRankTwoSatakeScale : ℝ :=
  1 + 2 * Real.sqrt F.canonicalTopologicalData.residueCardinality +
    ∫ g, ‖standardHeckeElement F 1 1 g‖ ∂sphericalHaar F 1

private theorem scale_bounds :
    0 < kpRankTwoSatakeScale F ∧
    2 * Real.sqrt F.canonicalTopologicalData.residueCardinality ≤ kpRankTwoSatakeScale F ∧
    (∫ g, ‖standardHeckeElement F 1 1 g‖ ∂sphericalHaar F 1) ≤ kpRankTwoSatakeScale F := by
  have h : 0 ≤ ∫ g, ‖standardHeckeElement F 1 1 g‖ ∂sphericalHaar F 1 :=
    integral_nonneg fun _ => norm_nonneg _
  have := Real.sqrt_nonneg (F.canonicalTopologicalData.residueCardinality : ℝ)
  unfold kpRankTwoSatakeScale
  constructor
  · linarith
  · constructor <;> linarith

/-- Normalize the first standard scalar by a square root of the top scalar
and place its real part in a bounded coordinate. -/
def kpRankTwoSatakeCoordinate (δ : ℂ) (s : Eigenvalues 2) : ℝ :=
  1 / 2 + (conj δ * standardHeckeScalar F s 1).re / (2 * kpRankTwoSatakeScale F)

variable {F} {δ : ℂ} {s t : Eigenvalues 2}

private theorem conj_mul_unit (hδ : ‖δ‖ = 1) : conj δ * δ = 1 := by
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hδ]
  norm_num

private theorem real_first_scalar (hδ : ‖δ‖ = 1) (hs : KPUnitarySatakeParameter F s)
    (htop : standardHeckeScalar F s 2 = δ ^ 2) :
    ((conj δ * standardHeckeScalar F s 1).re : ℂ) = conj δ * standardHeckeScalar F s 1 := by
  obtain ⟨A, hA, hs⟩ := hs
  have he := PairedHecke.standardHeckeScalar_map_inv_mul_last F s 1
  rw [← conjSpectrum_eq_map_inv_of_hasSphericalHeckeSpectrum F A hA hs,
    standardHeckeScalar_conjSpectrum] at he
  change conj (standardHeckeScalar F s 1) * standardHeckeScalar F s 2 =
    standardHeckeScalar F s 1 at he
  rw [htop] at he
  apply Complex.conj_eq_iff_re.mp
  rw [map_mul, starRingEnd_self_apply]
  calc
    _ = conj δ * (conj (standardHeckeScalar F s 1) * δ ^ 2) := by
      conv_lhs => rw [← one_mul (δ * _), ← conj_mul_unit hδ]
      ring
    _ = _ := by rw [he]

/-- Unitarity gives a common bound for this coordinate. -/
theorem kpRankTwoSatakeCoordinate_mem (hδ : ‖δ‖ = 1) (hs : KPUnitarySatakeParameter F s) :
    kpRankTwoSatakeCoordinate F δ s ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨A, hA, hspec⟩ := hs
  obtain ⟨χ, hχ, -⟩ := exists_isSatakeCharacter_of_hasSphericalHeckeSpectrum hspec
  have hb := (KPUnitarySatakeParameter.bound_star ⟨A, hA, hspec⟩ hχ
    (standardHeckeElement F 1 1)).1
  rw [hχ] at hb
  have he := Complex.abs_re_le_norm (conj δ * standardHeckeScalar F s 1)
  rw [norm_mul, Complex.norm_conj, hδ, one_mul] at he
  obtain ⟨hl, hr⟩ := abs_le.mp (he.trans (hb.trans (scale_bounds F).2.2))
  have h := (scale_bounds F).1
  simp only [kpRankTwoSatakeCoordinate, Set.mem_Icc]
  constructor <;> field_simp <;> linarith

/-- With common top scalar a single real coordinate detects the full rank-two parameter. -/
theorem kpRankTwoSatakeCoordinate_inj (hδ : ‖δ‖ = 1)
    (hs : KPUnitarySatakeParameter F s) (ht : KPUnitarySatakeParameter F t)
    (hs' : standardHeckeScalar F s 2 = δ ^ 2) (ht' : standardHeckeScalar F t 2 = δ ^ 2)
    (he : kpRankTwoSatakeCoordinate F δ s = kpRankTwoSatakeCoordinate F δ t) : s = t := by
  have h := (scale_bounds F).1
  unfold kpRankTwoSatakeCoordinate at he
  have h1 := (div_left_inj' (show 2 * kpRankTwoSatakeScale F ≠ 0 by positivity)).mp
    (add_left_cancel he)
  have h2 := congrArg Complex.ofReal h1
  rw [real_first_scalar hδ hs hs', real_first_scalar hδ ht ht'] at h2
  apply eq_of_standardHeckeScalar_eq F
  intro i
  fin_cases i
  · exact (standardHeckeScalar_zero F s).trans (standardHeckeScalar_zero F t).symm
  · exact mul_left_cancel₀ (by simp [show δ ≠ 0 from norm_ne_zero_iff.mp (by simp [hδ])]) h2
  · exact hs'.trans ht'.symm

/-- Polynomial functional calculus in the affine rescaling of the first Hecke element. -/
def kpRankTwoSatakePolynomial (F : PadicField.{0} p) (δ : ℂ) (R : ℝ[X]) :
    SphericalHeckeAlgebra F 1 :=
  R.eval₂ ((algebraMap ℂ _).comp Complex.ofRealHom)
    (algebraMap ℂ _ (1 / 2) + (conj δ / (2 * kpRankTwoSatakeScale F : ℂ)) •
      standardHeckeElement F 1 1)

variable {χ : SphericalHeckeAlgebra F 1 →ₐ[ℂ] ℂ}

private theorem polynomial_eval (hχ : IsSatakeCharacter F 1 s χ)
    (hr : ((conj δ * standardHeckeScalar F s 1).re : ℂ) = conj δ * standardHeckeScalar F s 1)
    (R : ℝ[X]) : χ (kpRankTwoSatakePolynomial F δ R) =
      Complex.ofReal (R.eval (kpRankTwoSatakeCoordinate F δ s)) := by
  let f := (algebraMap ℂ (SphericalHeckeAlgebra F 1)).comp Complex.ofRealHom
  let H := algebraMap ℂ (SphericalHeckeAlgebra F 1) (1 / 2) +
    (conj δ / (2 * kpRankTwoSatakeScale F : ℂ)) • standardHeckeElement F 1 1
  have hf : χ.toRingHom.comp f = Complex.ofRealHom := by
    ext x
    exact χ.commutes _
  have hH : χ.toRingHom H = Complex.ofRealHom (kpRankTwoSatakeCoordinate F δ s) := by
    change χ H = (kpRankTwoSatakeCoordinate F δ s : ℂ)
    unfold H kpRankTwoSatakeCoordinate
    rw [map_add, χ.commutes, Algebra.algebraMap_self_apply, map_smul, hχ,
      smul_eq_mul, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_div, hr,
      Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  change χ.toRingHom (R.eval₂ f H) = _
  rw [R.hom_eval₂, hf, hH, eval₂_at_apply]
  rfl

/-- The test works simultaneously on all unitarizable parameters of the given determinant. -/
theorem kpRankTwoSatakePolynomial_eval (hδ : ‖δ‖ = 1) (hs : KPUnitarySatakeParameter F s)
    (htop : standardHeckeScalar F s 2 = δ ^ 2) (hχ : IsSatakeCharacter F 1 s χ) (R : ℝ[X]) :
    χ (kpRankTwoSatakePolynomial F δ R) = Complex.ofReal (R.eval (kpRankTwoSatakeCoordinate F δ s)) :=
  polynomial_eval hχ (real_first_scalar hδ hs htop) R

/-- The amplitude of the rescaled spherical coordinate on a unitary line. -/
def kpRankTwoSatakeAmplitude (F : PadicField.{0} p) : ℝ :=
  Real.sqrt F.canonicalTopologicalData.residueCardinality / kpRankTwoSatakeScale F

theorem kpRankTwoSatakeAmplitude_bounds (F : PadicField.{0} p) :
    kpRankTwoSatakeAmplitude F ∈ Set.Ioc (0 : ℝ) (1/2) := by
  have hq : (0 : ℝ) < F.canonicalTopologicalData.residueCardinality := by
    exact_mod_cast lt_trans Nat.zero_lt_one F.canonicalTopologicalData.residueCardinality_gt_one
  have h := (scale_bounds F).1
  unfold kpRankTwoSatakeAmplitude
  exact ⟨div_pos (Real.sqrt_pos.mpr hq) h, (div_le_iff₀ h).mpr (by linarith [(scale_bounds F).2.1])⟩

/-- Evaluation on a pair of unitary parameters with opposite phases after removing `δ`. -/
theorem kpRankTwoSatakePolynomial_cos (hδ : ‖δ‖ = 1) (z : Fin 2 → ℂˣ) (θ : ℝ)
    (h₀ : (z 0 : ℂ) = δ * Complex.exp (θ * Complex.I))
    (h₁ : (z 1 : ℂ) = δ * Complex.exp (-(θ : ℂ) * Complex.I))
    (hχ : IsSatakeCharacter F 1 (Eigenvalues.ofTuple z) χ) (R : ℝ[X]) :
    χ (kpRankTwoSatakePolynomial F δ R) =
      Complex.ofReal (R.eval (1/2 + kpRankTwoSatakeAmplitude F * Real.cos θ)) := by
  let q := Real.sqrt (F.canonicalTopologicalData.residueCardinality : ℝ)
  have hsum : standardHeckeScalar F (Eigenvalues.ofTuple z) 1 =
      (q : ℂ) * ((z 0 : ℂ) + z 1) := by
    simp [standardHeckeScalar, elementaryCoefficient, Eigenvalues.eulerPolynomial_ofTuple,
      Fin.prod_univ_two, mul_coeff_one, coeff_sub, coeff_one, q]
  have he : conj δ * standardHeckeScalar F (Eigenvalues.ofTuple z) 1 =
      ((2 * q * Real.cos θ : ℝ) : ℂ) := by
    rw [hsum, h₀, h₁, Complex.exp_mul_I, Complex.exp_mul_I, Complex.sin_neg, Complex.cos_neg,
      Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos]
    conv_rhs => rw [← one_mul (2 * _ * _), ← conj_mul_unit hδ]
    ring
  rw [polynomial_eval hχ (δ := δ) (by rw [he, Complex.ofReal_re])]
  unfold kpRankTwoSatakeCoordinate kpRankTwoSatakeAmplitude
  rw [he, Complex.ofReal_re]
  dsimp only [q]
  congr 2
  ring

end Langlands.KazhdanPatterson

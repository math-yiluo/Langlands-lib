import Langlands.HarmonicAnalysis.PadicRectangularHaarScalingProof
import Langlands.Representation.GodementJacquet.RegularMatrixHaarDensity

/-!
# A determinant change of variables for rectangular matrices

The map `(A, X) ↦ (A, A * X)` on the product of a general linear group and a
rectangular matrix space carries the determinant-weighted product measure to the
product additive measure on the invertible locus of the first factor.
-/

noncomputable section

set_option autoImplicit false

open MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Langlands.GodementJacquet

open Langlands.GeneralLinear Langlands.HarmonicAnalysis
open Langlands.RankinSelberg Langlands.RankinSelberg.GLDeterminantDensity

variable (K : Type*) [Field K] [TopologicalSpace K] [IsTopologicalDivisionRing K] [T2Space K]
  [SecondCountableTopology K] [LocallyCompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- Weighting by `χ (det A) ^ (b + a)` before substituting `Y = A * X`
cancels both the group density of `GL b` and the Jacobian on `b` by `a` matrices. -/
def RectangularDeterminantChangeOfVariablesFor : Prop :=
  ∀ (b a : ℕ) [MeasurableSpace (GeneralLinear b K)] [BorelSpace (GeneralLinear b K)]
    (ν : Measure K) [ν.IsAddHaarMeasure] (χ : K →*₀ ℝ≥0),
    Continuous χ →
    (∀ x : K, x ≠ 0 → ν.map (fun y => x * y) = (χ x)⁻¹ • ν) →
    ∀ (μ : Measure (Matrix (Fin b) (Fin b) K))
      (ρ : Measure (Matrix (Fin b) (Fin a) K)) [ρ.IsAddHaarMeasure] [SFinite ρ],
      ((((weightedRestriction b χ μ).prod ρ).withDensity
        (fun p => (χ p.1.val.det : ℝ≥0∞) ^ (b + a))).map
          (fun p => (p.1.val, p.1.val * p.2))) =
        (μ.restrict (range (Units.val : GeneralLinear b K → Matrix (Fin b) (Fin b) K))).prod ρ

theorem rectangularDeterminantChangeOfVariables :
    RectangularDeterminantChangeOfVariablesFor K := by
  intro b a _ _ ν _ χ hχ hscale μ ρ _ _
  let d (A : GeneralLinear b K) : ℝ≥0∞ := (χ A.val.det : ℝ≥0∞)
  let η := weightedRestriction b χ μ
  let η₀ := additiveRestriction b μ
  have he := (isOpenEmbedding_generalLinear_val (K := K) b).measurableEmbedding
  have hv : Measurable (Units.val : GeneralLinear b K → Matrix (Fin b) (Fin b) K) :=
    he.measurable
  have hd : Measurable d :=
    (hχ.comp (continuous_id.matrix_det)).measurable.comp hv |>.coe_nnreal_ennreal
  have hn (A : GeneralLinear b K) : χ A.val.det ≠ 0 :=
    (map_ne_zero χ).mpr A.det_ne_zero
  have hd0 (A : GeneralLinear b K) (j : ℕ) : d A ^ j ≠ 0 :=
    pow_ne_zero _ (ENNReal.coe_ne_zero.mpr (hn A))
  have hdt (A : GeneralLinear b K) (j : ℕ) : d A ^ j ≠ ∞ := by
    change (χ A.val.det : ℝ≥0∞) ^ j ≠ ∞
    rw [← ENNReal.coe_pow]
    exact ENNReal.coe_ne_top
  let T (p : GeneralLinear b K × Matrix (Fin b) (Fin a) K) := (p.1.val, p.1.val * p.2)
  have hv₁ : Measurable (fun p : GeneralLinear b K × Matrix (Fin b) (Fin a) K =>
      p.1.val) := hv.comp measurable_fst
  have hT : Measurable T := by
    refine hv₁.prodMk (Measurable.of_eval_matrix _ fun i j => ?_)
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun k _ => (hv₁.eval_matrix).mul (measurable_snd.eval_matrix)
  have hreg : η₀.map Units.val = μ.restrict (range (Units.val :
      GeneralLinear b K → Matrix (Fin b) (Fin b) K)) := he.map_comap μ
  have htarget :
      (η₀.prod ρ).map (fun p => (p.1.val, p.2)) =
        (μ.restrict (range (Units.val : GeneralLinear b K → Matrix (Fin b) (Fin b) K))).prod ρ := by
    change (η₀.prod ρ).map (Prod.map Units.val id) = _
    rw [← Measure.map_prod_map η₀ ρ hv measurable_id, Measure.map_id, hreg]
  change (((η.prod ρ).withDensity (fun p => d p.1 ^ (b + a))).map T) = _
  rw [← htarget]
  apply Measure.ext_of_lintegral
  intro f hf
  have hF : Measurable (fun p : GeneralLinear b K × Matrix (Fin b) (Fin a) K =>
      f (p.1.val, p.2)) := hf.comp (hv₁.prodMk measurable_snd)
  have hslice (A : GeneralLinear b K) :
      Measurable (fun Y : Matrix (Fin b) (Fin a) K => f (A.val, Y)) :=
    hf.comp (measurable_const.prodMk measurable_id)
  have hA (A : GeneralLinear b K) :
      (∫⁻ X, f (A.val, A.val * X) ∂ρ) = (d A ^ a)⁻¹ * ∫⁻ Y, f (A.val, Y) ∂ρ := by
    have hX : Measurable (fun X : Matrix (Fin b) (Fin a) K => A.val * X) :=
      (continuous_const.matrix_mul continuous_id).measurable
    have hmap := haarMeasure_map_rectangular ν χ hscale ρ A.val
      (1 : Matrix (Fin a) (Fin a) K) A.det_ne_zero (by simp)
    simp only [Matrix.mul_one, Matrix.det_one, map_one, Fintype.card_fin, one_pow, mul_one] at hmap
    rw [← lintegral_map (hslice A) hX, hmap, lintegral_smul_measure]
    change (↑((χ A.val.det ^ a)⁻¹) : ℝ≥0∞) * _ = ((χ A.val.det : ℝ≥0∞) ^ a)⁻¹ * _
    rw [← ENNReal.coe_pow, ENNReal.coe_inv (pow_ne_zero _ (hn A))]
  have hweight (A : GeneralLinear b K) : (weight b χ A : ℝ≥0∞) = (d A ^ b)⁻¹ := by
    rw [weight_eq, ENNReal.coe_pow, ENNReal.coe_inv (hn A), ← ENNReal.inv_pow]
  have hD : Measurable (fun p : GeneralLinear b K × Matrix (Fin b) (Fin a) K =>
      d p.1 ^ (b + a)) :=
    (hd.comp measurable_fst).pow_const _
  have hFT : Measurable (fun p => f (T p)) := hf.comp hT
  have hdf : Measurable (fun p : GeneralLinear b K × Matrix (Fin b) (Fin a) K =>
      d p.1 ^ (b + a) * f (T p)) := hD.mul hFT
  rw [lintegral_map hf hT, lintegral_withDensity_eq_lintegral_mul _ hD hFT]
  simp only [Pi.mul_apply]
  rw [lintegral_prod _ hdf.aemeasurable,
    lintegral_map hf (hv₁.prodMk measurable_snd), lintegral_prod _ hF.aemeasurable]
  calc
    (∫⁻ A, ∫⁻ X, d A ^ (b + a) * f (T (A, X)) ∂ρ ∂η) =
        ∫⁻ A, d A ^ b * (∫⁻ Y, f (A.val, Y) ∂ρ) ∂η := by
      apply lintegral_congr
      intro A
      change (∫⁻ X, d A ^ (b + a) * f (A.val, A.val * X) ∂ρ) = _
      have hAX : Measurable (fun X : Matrix (Fin b) (Fin a) K => f (A.val, A.val * X)) :=
        (hslice A).comp (continuous_const.matrix_mul continuous_id).measurable
      rw [lintegral_const_mul _ hAX, hA A,
        ← mul_assoc, pow_add, mul_assoc (d A ^ b), ENNReal.mul_inv_cancel (hd0 A a) (hdt A a), mul_one]
    _ = ∫⁻ A, ∫⁻ Y, f (A.val, Y) ∂ρ ∂η₀ := by
      change (∫⁻ A, d A ^ b * (∫⁻ Y, f (A.val, Y) ∂ρ)
        ∂η₀.withDensity (fun A => (weight b χ A : ℝ≥0∞))) = _
      have hG : Measurable (fun A : GeneralLinear b K =>
          d A ^ b * (∫⁻ Y, f (A.val, Y) ∂ρ)) :=
        (hd.pow_const b).mul hF.lintegral_prod_right'
      rw [lintegral_withDensity_eq_lintegral_mul _
        (continuous_weight b χ hχ).measurable.coe_nnreal_ennreal hG]
      apply lintegral_congr
      intro A
      simp only [Pi.mul_apply, hweight, ← mul_assoc,
        ENNReal.inv_mul_cancel (hd0 A b) (hdt A b), one_mul]

end Langlands.GodementJacquet

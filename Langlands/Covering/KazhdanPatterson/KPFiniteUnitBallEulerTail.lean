import Langlands.BruhatTits.SpecialCompact.GeneralLinearIntegralCartanProof
import Langlands.Covering.KazhdanPatterson.KPArchimedeanCompletionTail
import Langlands.Covering.KazhdanPatterson.KPFiniteCompletionTail
import Langlands.Covering.KazhdanPatterson.KPFiniteUnitBallTail

/-! # Finite Euler tails at the norm unit ball -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter IsDedekindDomain MeasureTheory Set ValuativeRel
open Langlands.Global Langlands.Global.CompletionPadic
open Langlands.LocalFactor.PadicAbelian (spectralVariable)
open Langlands.GeneralLinear.Iwasawa (IsUniformizingElement)
open NumberField hiding FinitePlace
open scoped Classical ENNReal _root_.Topology

universe u

variable {K : Type u} [Field K] [NumberField K] (v : FinitePlace K)

set_option hygiene false in local notation "F" => FiniteCompletion K v
set_option hygiene false in local notation "q" => (Ideal.absNorm v.asIdeal : ℝ)

private theorem kpFiniteResidueNorm_gt_one : 1 < q := by
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v

/-- Ratio of the trivial finite Euler factors at `1 + z` and `z`. -/
def kpFiniteEulerRatio (z : ℂ) : ℂ :=
  (1 - spectralVariable (topologicalData v) z) /
    (1 - spectralVariable (topologicalData v) (z + 1))

/-- The real formula for the local Euler ratio. -/
def kpFiniteEulerRealRatio (t : ℝ) : ℝ :=
  (1 - q⁻¹ ^ t) / (1 - q⁻¹ ^ (t + 1))

theorem kpFiniteEulerRatio_ofReal (t : ℝ) :
    kpFiniteEulerRatio v (t : ℂ) = (kpFiniteEulerRealRatio v t : ℂ) := by
  have hq : 0 < q := zero_lt_one.trans (kpFiniteResidueNorm_gt_one v)
  have hspec (s : ℝ) : spectralVariable (topologicalData v) (s : ℂ) =
      ((q⁻¹ ^ s : ℝ) : ℂ) := by
    rw [spectralVariable, HeckeEulerProduct.residueCardinality_eq,
      ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
      Real.rpow_def_of_pos (inv_pos.mpr hq), Real.log_inv]
    congr 2
    ring
  rw [kpFiniteEulerRatio, kpFiniteEulerRealRatio,
    show (t : ℂ) + 1 = ((t + 1 : ℝ) : ℂ) by simp only [Complex.ofReal_add, Complex.ofReal_one],
    hspec t, hspec (t + 1)]
  push_cast
  rfl

theorem kpFiniteEulerRealRatio_pos {t : ℝ} (ht : 0 < t) :
    0 < kpFiniteEulerRealRatio v t := by
  have hq := kpFiniteResidueNorm_gt_one v
  have hpos : 0 ≤ q⁻¹ := inv_nonneg.mpr (zero_lt_one.trans hq).le
  have hlt : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  exact div_pos (sub_pos.mpr (Real.rpow_lt_one hpos hlt ht))
    (sub_pos.mpr (Real.rpow_lt_one hpos hlt (by linarith)))

theorem tendsto_kpFiniteEulerRealRatio :
    Tendsto (kpFiniteEulerRealRatio v) (𝓝 (0 : ℝ)) (𝓝 0) := by
  have hq := kpFiniteResidueNorm_gt_one v
  have hpow := Real.continuous_const_rpow
    (inv_pos.mpr (zero_lt_one.trans hq)).ne'
  have hcont : ContinuousAt (kpFiniteEulerRealRatio v) 0 :=
    (continuous_const.sub hpow).continuousAt.div
      (continuous_const.sub (hpow.comp (continuous_id.add continuous_const))).continuousAt
      (by simpa only [id_eq, zero_add, Real.rpow_one] using
        sub_ne_zero.mpr (inv_lt_one_of_one_lt₀ hq).ne')
  simpa only [kpFiniteEulerRealRatio, Real.rpow_zero, sub_self, zero_div] using hcont.tendsto

theorem kpFiniteCompletion_unitBall :
    {t : F | ‖t‖ ≤ 1} = (v.adicCompletionIntegers K : Set F) := by
  ext t
  change ‖t‖ ≤ 1 ↔ t ∈ v.adicCompletionIntegers K
  rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers,
    Valued.toNormedField.norm_le_one_iff]

private local instance : ValuativeRel F := (topologicalData v).valuativeRel
private local instance : IsNonarchimedeanLocalField F := (topologicalData v).localField

variable [MeasurableSpace F] [BorelSpace F]

/-- Inverse tail with its local Euler multiplier, in the variable `z = n * t`. -/
def kpFiniteUnitBallEulerTailMeasure (μ : Measure F) (n : ℕ) (ξ : Fˣ) (t : ℝ) : Measure F :=
  if 0 < t then ENNReal.ofReal (kpFiniteEulerRealRatio v ((n : ℝ) * t)) •
    (((μ.restrict (kpNormPowerTail n ξ)).withDensity
      (fun x => ENNReal.ofReal (‖x‖ ^ (-1 - t)))).map Inv.inv)
  else 0

omit [MeasurableSpace F] [BorelSpace F] in
private theorem powerClassSet_mul_pow (n : ℕ) (ξ b : Fˣ) :
    powerClassSet n (ξ * b ^ n) = powerClassSet n ξ := by
  ext x
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨b * w, by simpa only [mul_pow, mul_assoc] using hw⟩
  · rintro ⟨w, hw⟩
    refine ⟨b⁻¹ * w, ?_⟩
    simpa only [mul_pow, inv_pow, mul_assoc, mul_inv_cancel_left] using hw

/-- The finite unit-ball cutoff tail is open and has finite Euler-scaled inverse
measures. Their mass on a neighborhood of zero tends to `|n|ᵥ / n`. -/
def KPFiniteUnitBallEulerTailStatement
    {K : Type u} [Field K] [NumberField K] (v : FinitePlace K) [MeasurableSpace F] [BorelSpace F] : Prop :=
  ∀ (n : ℕ) [NeZero n], (primitiveRoots n K).Nonempty →
    ∀ (μ : Measure F) [μ.IsAddHaarMeasure],
      μ (v.adicCompletionIntegers K : Set F) = 1 →
      ∀ ξ : Fˣ,
        IsOpen (kpNormPowerTail n ξ) ∧
        (∀ t, IsFiniteMeasure (kpFiniteUnitBallEulerTailMeasure v μ n ξ t)) ∧
        ∀ {U : Set F}, IsOpen U → 0 ∈ U →
          Tendsto (fun t => (kpFiniteUnitBallEulerTailMeasure v μ n ξ t).real U)
            (𝓝[>] (0 : ℝ)) (𝓝 (HeightOneSpectrum.adicAbv K v (n : K) / (n : ℝ)))

theorem kpFiniteUnitBallEulerTail : KPFiniteUnitBallEulerTailStatement v := by
  intro n hn hζ μ hμ hvol ξ
  have hnF : (n : F) ≠ 0 := by
    rw [← map_natCast (NumberField.FinitePlace.embedding v)]
    exact (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr (NeZero.ne n))
  let ϖ := Langlands.GroupScheme.SplitTorusValuation.uniformizerUnit F
  have hϖ : IsUniformizingElement (valuation F) ϖ :=
    Langlands.BruhatTits.SpecialCompact.uniformizerUnit_isUniformizingElement F
  obtain ⟨b, hb⟩ := kpFiniteUnitBallTail hϖ n (NeZero.ne n) ξ
  have hA : kpFinitePowerTail hϖ n (ξ * b ^ n) = kpNormPowerTail n ξ := by
    have hball : uniformizerBall ϖ 0 = {t : F | ‖t‖ ≤ 1} := by
      rw [uniformizerBall_zero]
      exact Set.ext (HeckeEulerProduct.mem_integers_iff v)
    rw [hb, hball, powerClassSet_mul_pow, kpNormPowerTail]
    ext t
    change (¬ ‖t‖ ≤ 1) ∧ _ ↔ (1 < ‖t‖) ∧ _
    rw [not_le]
  have hmeasure (t : ℝ) : kpFiniteUnitBallEulerTailMeasure v μ n ξ t =
      kpFiniteEulerTailMeasure hϖ μ n (ξ * b ^ n) t := by
    by_cases ht : 0 < t
    · have hq := kpFiniteResidueNorm_gt_one v
      have hq' : 0 ≤ q⁻¹ := inv_nonneg.mpr (zero_lt_one.trans hq).le
      have hden : 0 ≤ 1 - q⁻¹ ^ (1 + (n : ℝ) * t) := sub_nonneg.mpr
        (Real.rpow_lt_one hq' (inv_lt_one_of_one_lt₀ hq) (by positivity)).le
      simp only [kpFiniteUnitBallEulerTailMeasure, kpFiniteEulerTailMeasure,
        kpFinitePowerTailMeasure, ite_eq_left ht, hA]
      rw [← smul_assoc, smul_eq_mul]
      simp only [kpFiniteCompletion_residueAbs_eq_norm v, kpFiniteCompletion_uniformizerNorm v hϖ]
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (Real.rpow_nonneg hq' _),
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hden), mul_comm _ (1 - _), ← div_eq_mul_inv,
        add_comm 1, kpFiniteEulerRealRatio]
    · simp [kpFiniteUnitBallEulerTailMeasure, kpFiniteEulerTailMeasure, kpFinitePowerTailMeasure, ht]
  refine ⟨(isOpen_lt continuous_const continuous_norm).inter (isOpen_powerClassSet hnF ξ), ?_, ?_⟩
  · intro t
    rw [hmeasure]
    exact isFiniteMeasure_kpFiniteEulerTailMeasure hϖ μ hnF _ t
  · intro U hU h0
    simp_rw [hmeasure]
    exact tendsto_kpFiniteCompletionEulerTail v n hζ hϖ (ξ * b ^ n) μ hvol hU h0

end Langlands.KazhdanPatterson

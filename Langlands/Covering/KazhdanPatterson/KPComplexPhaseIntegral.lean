import Langlands.Analysis.CompactLinearParameterIntegralProof
import Langlands.Global.RankinSelberg.ComplexGodementJacquetComparison
import Langlands.Global.RankinSelberg.ComplexJacquetChamberConvergence
import Langlands.Representation.Archimedean.ComplexStrictLanglandsQuotient
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Phase-twisted open-cell integrals of complex standard modules
-/

noncomputable section

open MeasureTheory
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.ComplexExceptional

open Langlands.Archimedean
open Langlands.Archimedean.ComplexGramFormula (complexPositionExponent)
open Langlands.Archimedean.ComplexPartialJacquet (IsStrictlyDominant norm_principalSeriesCharacter)
open Langlands.Archimedean.ComplexStrictLanglandsQuotient (isPhasePower)
open Langlands.GeneralLinear (weylLong)
open Langlands.HarmonicAnalysis (AdditiveHaarMeasure)
open Langlands.LocalFactor.Archimedean (ComplexCharacterData)
open Global.RankinSelbergGlobal
open ComplexJacquetUnipotentMeasure (entryHaar entryHaar_sigmaFinite)
open ComplexJacquetChamberConvergence (radialChar sphericalMajorant sphericalMajorant_mem
  complexJacquetOpenCellConvergence)
open ComplexLocalIwasawa (alpha continuous_alpha kpart continuous_kpart npart
  conjTorus conjTorus_val logTorus_neg npart_mul_logTorus_mul_kpart)
open ComplexLocalWhittakerGauge (logTorus)

attribute [local instance] Global.RankinSelbergGlobal.ArchimedeanLocal.archimedeanComplexGLMeasurable
  Global.RankinSelbergGlobal.ArchimedeanLocal.archimedeanComplexGLBorel
  Global.RankinSelbergGlobal.ArchimedeanLocal.archimedeanComplexNMeasurable
  Global.RankinSelbergGlobal.ArchimedeanLocal.archimedeanComplexNBorel

open scoped Langlands.Archimedean.ComplexDuality

variable {r : ℕ}
local notation "G" => Langlands.GeneralLinear (r + 1) ℂ
local notation "N" => GeneralLinear.upperUnipotent (r + 1) ℂ
local notation "K" => unitaryCompact ℂ (r + 1)
local notation "Mat" => Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ
local notation "w" => weylLong (r + 1) ℂ
private abbrev Phase := {z : ℂ // z ∈ Metric.sphere (0 : ℂ) 1}
local notation "Y" => K × Phase

/-- A continuous function of absolute value one on the upper unipotent group of `GL_{r+1}(ℂ)`. -/
structure UnipotentPhase (r : ℕ) where
  /-- The function. -/
  toFun : GeneralLinear.upperUnipotent (r + 1) ℂ → ℂ
  continuous : Continuous toFun
  norm_eq : ∀ u, ‖toFun u‖ = 1

/-- The open-cell integral `∫_N f(w₀ u g) θ(u) du` for the entry-product Haar measure. -/
def phaseIntegral (θ : UnipotentPhase r) (μ : AdditiveHaarMeasure ℂ) (f : G → ℂ) (g : G) : ℂ :=
  ∫ u, f (w * u.val * g) * θ.toFun u ∂entryHaar μ (r + 1)

private def expUnits (y : Fin (r + 1) → ℝ) (i : Fin (r + 1)) : ℂˣ :=
  Units.mk0 (Real.exp (y i) : ℂ) (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))

private theorem continuous_expUnits (i : Fin (r + 1)) : Continuous (fun y => expUnits y i) := by
  rw [Units.continuous_iff]
  constructor
  · exact Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_apply i))
  · change Continuous (fun y : Fin (r + 1) → ℝ => (Real.exp (y i) : ℂ)⁻¹)
    simp_rw [← Complex.ofReal_inv, ← Real.exp_neg]
    exact Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_apply i).neg)

private def borelScalar (χ : ℕ → ℂˣ → ℂ) (x : G) : ℂ :=
  principalSeriesCharacter ℂ (r + 1) χ (expUnits (alpha x))

private theorem apply_mul_eq_borelScalar {χ : ℕ → ℂˣ → ℂ}
    {f : G → ℂ} (hf : f ∈ principalSeries ℂ (r + 1) χ) (x g : G) :
    f (x * g) = borelScalar χ x * f ((kpart x).val * g) := by
  let y := alpha x
  let u := conjTorus (-y) (npart x)
  have hx : logTorus y * u.val * (kpart x).val = x := by
    change logTorus y * (conjTorus (-y) (npart x)).val * (kpart x).val = _
    rw [conjTorus_val, logTorus_neg, inv_inv]
    calc
      _ = (npart x).val * logTorus y * (kpart x).val := by group
      _ = x := npart_mul_logTorus_mul_kpart x
  have he := hf.2 (expUnits y) u ((kpart x).val * g)
  change f (logTorus y * u.val * ((kpart x).val * g)) = _ at he
  rwa [← mul_assoc, hx] at he

private theorem continuous_positionCharacter (ds : List ComplexCharacterData) (i : ℕ) :
    Continuous (complexPositionCharacter ds i) := by
  induction ds generalizing i with
  | nil => exact continuous_const
  | cons d ds ih =>
    cases i with
    | zero => exact Units.continuous_val.comp d.character.continuous
    | succ i => exact ih i

private theorem continuous_borelScalar (ds : List ComplexCharacterData) :
    Continuous (borelScalar (r := r) (complexPositionCharacter ds)) := by
  unfold borelScalar principalSeriesCharacter
  apply continuous_finsetProd _ fun i _ => ?_
  have ht := (continuous_expUnits (r := r) i).comp continuous_alpha
  refine ((continuous_positionCharacter ds i).comp ht).mul ?_
  refine (Complex.continuous_ofReal.comp ((Units.continuous_val.comp ht).norm.pow _)).cpow
    continuous_const fun x => ?_
  exact Complex.ofReal_mem_slitPlane.mpr (pow_pos (norm_pos_iff.mpr (expUnits (alpha x) i).ne_zero) _)

private theorem radialPhasePower (t : ℕ → ℝ) :
    ComplexPartialJacquet.IsPhasePower (radialChar t) (fun i => (t i : ℂ)) where
  eq := by intro l z; simp [radialChar, ComplexGramFormula.norm_phaseUnit]
  one := by intro l; simp [radialChar]
  norm_phase := by intro l z; simp [radialChar, ComplexGramFormula.norm_phaseUnit]

private theorem norm_borelScalar_eq (ds : List ComplexCharacterData) (x : G) :
    ‖borelScalar (complexPositionCharacter ds) x‖ =
      ‖sphericalMajorant (r + 1) (fun i => (complexPositionExponent ds i).re) x‖ := by
  let t : ℕ → ℝ := fun i => (complexPositionExponent ds i).re
  have hs := apply_mul_eq_borelScalar (sphericalMajorant_mem (r + 1) t).1 x 1
  have hk : sphericalMajorant (r + 1) t (kpart x).val = 1 := by
    let κ : Matrix.unitaryGroup (Fin (r + 1)) ℂ := ⟨(kpart x).val.val, (kpart x).2⟩
    have hκ : Unitary.toUnits κ = (kpart x).val := Units.ext rfl
    rw [← hκ, sphericalMajorant, ComplexPrincipalSeriesExtension.extension_unitary]
  rw [mul_one, mul_one, hk, mul_one] at hs
  rw [hs]
  simp only [borelScalar, norm_principalSeriesCharacter (isPhasePower ds),
    norm_principalSeriesCharacter (radialPhasePower t), Complex.ofReal_re, t]

private def coefficient (ds : List ComplexCharacterData) (θ : UnipotentPhase r) (u : N) : ℂ :=
  borelScalar (complexPositionCharacter ds) (w * u.val) * θ.toFun u

private theorem continuous_coefficient (ds : List ComplexCharacterData) (θ : UnipotentPhase r) :
    Continuous (coefficient (r := r) ds θ) := by
  exact ((continuous_borelScalar ds).comp (continuous_const.mul continuous_subtype_val)).mul
    θ.continuous

private theorem coefficient_ne_zero (ds : List ComplexCharacterData) (θ : UnipotentPhase r) (u : N) :
    coefficient ds θ u ≠ 0 := by
  apply mul_ne_zero
  · unfold borelScalar principalSeriesCharacter
    refine Finset.prod_ne_zero_iff.mpr (fun i _ => mul_ne_zero ((isPhasePower ds).ne_zero _ _) ?_)
    exact Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr
      (pow_ne_zero _ (norm_ne_zero_iff.mpr (expUnits (alpha (w * u.val)) i).ne_zero))))
  · exact norm_ne_zero_iff.mp (by rw [θ.norm_eq u]; exact one_ne_zero)

private theorem integrable_coefficient (μ : AdditiveHaarMeasure ℂ) (ds : List ComplexCharacterData)
    (θ : UnipotentPhase r) (he : IsStrictlyDominant (complexPositionExponent ds) r) :
    Integrable (coefficient ds θ) (entryHaar μ (r + 1)) := by
  let t : ℕ → ℝ := fun i => (complexPositionExponent ds i).re
  have hdom : IsStrictlyDominant (fun i => (t i : ℂ)) r := by
    simpa only [IsStrictlyDominant, Complex.ofReal_re, t] using he
  have h := complexJacquetOpenCellConvergence r μ _ _ (radialPhasePower t) hdom _
    (sphericalMajorant_mem (r + 1) t).1 1
  refine h.norm.mono' (continuous_coefficient ds θ).aestronglyMeasurable (ae_of_all _ fun u => ?_)
  unfold coefficient
  rw [norm_mul, θ.norm_eq u, mul_one, norm_borelScalar_eq, mul_one]

private def unitPhaseCoord (ds : List ComplexCharacterData) (θ : UnipotentPhase r) (u : N) : Phase :=
  ⟨coefficient ds θ u / (‖coefficient ds θ u‖ : ℂ), by
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr (coefficient_ne_zero ds θ u))]⟩

private def compactCoordinates (ds : List ComplexCharacterData) (θ : UnipotentPhase r) (u : N) : Y :=
  (kpart (w * u.val), unitPhaseCoord ds θ u)

private theorem continuous_compactCoordinates (ds : List ComplexCharacterData) (θ : UnipotentPhase r) :
    Continuous (compactCoordinates (r := r) ds θ) := by
  refine (continuous_kpart.comp (continuous_const.mul continuous_subtype_val)).prodMk ?_
  exact ((continuous_coefficient ds θ).div
    (Complex.continuous_ofReal.comp (continuous_coefficient ds θ).norm)
    (fun u => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (coefficient_ne_zero ds θ u)))).subtype_mk _

private def compactMeasure (μ : AdditiveHaarMeasure ℂ) (ds : List ComplexCharacterData)
    (θ : UnipotentPhase r) : Measure Y :=
  ((entryHaar μ (r + 1)).withDensity (fun u => ‖coefficient ds θ u‖ₑ)).map (compactCoordinates ds θ)

private theorem compactMeasure_finite (μ : AdditiveHaarMeasure ℂ) (ds : List ComplexCharacterData)
    (θ : UnipotentPhase r) (he : IsStrictlyDominant (complexPositionExponent ds) r) :
    IsFiniteMeasure (compactMeasure (r := r) μ ds θ) := by
  have h := (hasFiniteIntegral_iff_enorm.mp (integrable_coefficient μ ds θ he).2)
  have : IsFiniteMeasure ((entryHaar μ (r + 1)).withDensity (fun u => ‖coefficient ds θ u‖ₑ)) :=
    ⟨by rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]⟩
  unfold compactMeasure
  infer_instance

private theorem openCellIntegral_compact (μ : AdditiveHaarMeasure ℂ) (ds : List ComplexCharacterData)
    (θ : UnipotentPhase r) {f : G → ℂ} (hf : f ∈ complexStandardModule (r + 1) ds) (g : G) :
    phaseIntegral θ μ f g =
      ∫ p : Y, (p.2 : ℂ) * f (p.1.val * g) ∂compactMeasure μ ds θ := by
  have : SigmaFinite (entryHaar μ (r + 1)) := entryHaar_sigmaFinite μ (r + 1)
  unfold compactMeasure phaseIntegral
  rw [integral_map (continuous_compactCoordinates ds θ).measurable.aemeasurable]
  · rw [integral_withDensity_eq_integral_toReal_smul (continuous_coefficient ds θ).enorm.measurable
      (ae_of_all _ fun _ => enorm_lt_top)]
    apply integral_congr_ae (ae_of_all _ fun u => ?_)
    change f (w * u.val * g) * θ.toFun u =
      ‖coefficient ds θ u‖ₑ.toReal •
        ((unitPhaseCoord ds θ u : ℂ) * f ((kpart (w * u.val)).val * g))
    rw [apply_mul_eq_borelScalar hf, toReal_enorm, Complex.real_smul]
    have hphase : (‖coefficient ds θ u‖ : ℂ) * (unitPhaseCoord ds θ u : ℂ) = coefficient ds θ u := by
      change (‖coefficient ds θ u‖ : ℂ) * (coefficient ds θ u / (‖coefficient ds θ u‖ : ℂ)) = _
      rw [mul_comm, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr
        (norm_ne_zero_iff.mpr (coefficient_ne_zero ds θ u)))]
    change _ = (‖coefficient ds θ u‖ : ℂ) * ((unitPhaseCoord ds θ u : ℂ) * f ((kpart (w * u.val)).val * g))
    rw [← mul_assoc, hphase, coefficient]
    ring
  · have hk : Continuous (fun p : Y => p.1.val * g) :=
      (continuous_subtype_val.comp continuous_fst).mul continuous_const
    exact ((continuous_subtype_val.comp continuous_snd).mul
      (hf.1.continuous.comp hk)).aestronglyMeasurable

private def leftAction (p : Y) : Mat →L[ℝ] Mat :=
  (ContinuousLinearMap.mul ℝ Mat) p.1.val.val

private theorem continuous_leftAction : Continuous (leftAction (r := r)) :=
  (ContinuousLinearMap.mul ℝ Mat).continuous.comp
    (Units.continuous_val.comp (continuous_subtype_val.comp continuous_fst))

private def compactExtension (μ : AdditiveHaarMeasure ℂ) (ds : List ComplexCharacterData)
    (θ : UnipotentPhase r) (f : G → ℂ) (x : Mat) : ℂ :=
  ∫ p : Y, (p.2 : ℂ) * unitsExtension f (leftAction p x) ∂compactMeasure μ ds θ

private theorem compactExtension_agrees (μ : AdditiveHaarMeasure ℂ) (ds : List ComplexCharacterData)
    (θ : UnipotentPhase r) {f : G → ℂ} (hf : f ∈ complexStandardModule (r + 1) ds) (g : G) :
    phaseIntegral θ μ f g = compactExtension μ ds θ f g.val := by
  rw [openCellIntegral_compact μ ds θ hf]
  unfold compactExtension
  apply integral_congr_ae (ae_of_all _ fun p => ?_)
  have h : leftAction p g.val = (p.1.val * g).val := rfl
  rw [h, unitsExtension_val]

private theorem compactExtension_regularity (μ : AdditiveHaarMeasure ℂ) (ds : List ComplexCharacterData)
    (θ : UnipotentPhase r) (he : IsStrictlyDominant (complexPositionExponent ds) r)
    {f : G → ℂ} (hf : f ∈ complexStandardModule (r + 1) ds) :
    ContDiffOn ℝ ∞ (compactExtension μ ds θ f) {x : Mat | IsUnit x} ∧
    ∀ x : Mat, IsUnit x →
      HasFDerivAt (compactExtension μ ds θ f)
        (∫ p : Y, (p.2 : ℂ) • ((fderiv ℝ (unitsExtension f) (leftAction p x)).comp (leftAction p))
          ∂compactMeasure μ ds θ) x := by
  have : IsFiniteMeasure (compactMeasure μ ds θ) := compactMeasure_finite μ ds θ he
  have h := Langlands.Analysis.compactLinearParameterIntegral Y Mat Mat (compactMeasure μ ds θ)
    Set.univ isCompact_univ {x | IsUnit x} isOpen_setOf_isUnit_matrix
    {x | IsUnit x} isOpen_setOf_isUnit_matrix (fun p => (p.2 : ℂ))
    (continuous_subtype_val.comp continuous_snd) leftAction continuous_leftAction (unitsExtension f)
    (contDiffOn_unitsExtension hf.1) (fun p _ x hx => p.1.val.isUnit.mul hx)
  unfold compactExtension
  simpa only [Measure.restrict_univ, Set.mem_ofPred_eq] using h

/-- Smoothness of the absolutely convergent phase-twisted open-cell integral. -/
theorem contMDiff_phaseIntegral (μ : AdditiveHaarMeasure ℂ) (ds : List ComplexCharacterData)
    (θ : UnipotentPhase r) (he : IsStrictlyDominant (complexPositionExponent ds) r)
    {f : G → ℂ} (hf : f ∈ complexStandardModule (r + 1) ds) :
    ContMDiff (matrixModel ℂ (r + 1)) 𝓘(ℝ, ℂ) ∞ (phaseIntegral θ μ f) :=
  contMDiff_of_contDiffOn (compactExtension_regularity μ ds θ he hf).1
    (compactExtension_agrees μ ds θ hf)

/-- The phase-twisted open-cell integral at `g` is bounded by a constant, independent of the
vector, times any bound for the vector on the translate `K g`. -/
theorem exists_norm_phaseIntegral_le (μ : AdditiveHaarMeasure ℂ) (ds : List ComplexCharacterData)
    (θ : UnipotentPhase r) (he : IsStrictlyDominant (complexPositionExponent ds) r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f ∈ complexStandardModule (r + 1) ds, ∀ (g : G) (B : ℝ),
      (∀ k : K, ‖f (k.val * g)‖ ≤ B) → ‖phaseIntegral θ μ f g‖ ≤ C * B := by
  have : IsFiniteMeasure (compactMeasure μ ds θ) := compactMeasure_finite μ ds θ he
  refine ⟨(compactMeasure μ ds θ).real Set.univ, measureReal_nonneg, fun f hf g B hB => ?_⟩
  rw [openCellIntegral_compact μ ds θ hf, mul_comm]
  refine norm_integral_le_of_norm_le_const (ae_of_all _ fun p => ?_)
  rw [norm_mul, mem_sphere_zero_iff_norm.mp p.2.2, one_mul]
  exact hB p.1

end Langlands.KazhdanPatterson.ComplexExceptional

import Langlands.Shimura.Unitary.HarrisBallInduced
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.ContinuousMap.Compact

/-! # The polynomial \(L^2\) space on the negative ball -/

noncomputable section

open MeasureTheory

open scoped NNReal

set_option autoImplicit false

namespace Langlands.Shimura

variable {r : ℕ}

local notation "V" => (Fin r → ℂ)
local notation "B" => harrisNegativeBallSet r

/-- The closed unit ball for the Euclidean norm in the coordinates `[z : 1]`. -/
def harrisClosedBallSet (r : ℕ) : Set (Fin r → ℂ) := {z | harrisBallNormSq z ≤ 1}

abbrev HarrisClosedBall (r : ℕ) := ↥(harrisClosedBallSet r)

theorem harrisNegativeBallSet_subset_closedBall : B ⊆ harrisClosedBallSet r :=
  fun z hz => ((mem_harrisNegativeBallSet_iff z).mp hz).le

theorem isCompact_harrisClosedBallSet : IsCompact (harrisClosedBallSet r) := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_le continuous_harrisBallNormSq continuous_const) ?_
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨1, fun z hz => ?_⟩
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have hi : Complex.normSq (z i) ≤ harrisBallNormSq z :=
    Finset.single_le_sum (f := fun i => Complex.normSq (z i))
      (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
  rw [Complex.normSq_eq_norm_sq] at hi
  have hz' : harrisBallNormSq z ≤ 1 := hz
  nlinarith [norm_nonneg (z i)]

instance : CompactSpace (HarrisClosedBall r) := isCompact_iff_compactSpace.mp
  isCompact_harrisClosedBallSet

local notation "D" => HarrisClosedBall r

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- A weight multiplying sections on the ball. The squared operator norm times the
invariant volume density is bounded. -/
structure BallSectionWeight (r : ℕ) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] where
  toFun : (Fin r → ℂ) → F →L[ℂ] F
  continuousOn : ContinuousOn toFun (harrisNegativeBallSet r)
  bound : ℝ≥0
  norm_sq_mul_density_le : ∀ z ∈ harrisNegativeBallSet r, ballDensity z * ‖toFun z‖ ^ 2 ≤ bound

variable (W : BallSectionWeight r F)

local notation "μ₀" => (volume.restrict (harrisNegativeBallSet r))

private instance : IsFiniteMeasure μ₀ := by
  constructor
  rw [Measure.restrict_apply_univ]
  exact (measure_mono harrisNegativeBallSet_subset_closedBall).trans_lt
    isCompact_harrisClosedBallSet.measure_lt_top

/-- Multiplication by the weight, represented as a function on the ambient affine space. -/
def ballWeightedFunction (f : C(D, F)) (z : V) : F := by
  classical
  exact if hz : z ∈ harrisClosedBallSet r then W.toFun z (f ⟨z, hz⟩) else 0

theorem ballWeightedFunction_apply_of_mem (f : C(D, F)) {z : V} (hz : z ∈ harrisClosedBallSet r) :
    ballWeightedFunction W f z = W.toFun z (f ⟨z, hz⟩) := dite_eq_left hz

theorem continuousOn_ballWeightedFunction (f : C(D, F)) :
    ContinuousOn (ballWeightedFunction W f) B := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h := (continuousOn_iff_continuous_domRestrict.mp W.continuousOn).clm_apply
    (f.continuous.comp (continuous_inclusion harrisNegativeBallSet_subset_closedBall))
  convert h using 1
  ext z
  exact ballWeightedFunction_apply_of_mem W f (harrisNegativeBallSet_subset_closedBall z.2)

private theorem ae_density_weighted_sq_le (f : C(D, F)) :
    ∀ᵐ z ∂μ₀, (ENNReal.ofReal (ballDensity z)).toReal * ‖ballWeightedFunction W f z‖ ^ 2 ≤
      W.bound * ‖f‖ ^ 2 := by
  rw [ae_restrict_iff' measurableSet_harrisNegativeBallSet]
  exact Filter.Eventually.of_forall fun z hz => by
    have hd := (one_le_ballDensity hz).trans' zero_le_one
    rw [ENNReal.toReal_ofReal hd,
      ballWeightedFunction_apply_of_mem W f (harrisNegativeBallSet_subset_closedBall hz)]
    have h := ((W.toFun z).le_opNorm (f ⟨z, harrisNegativeBallSet_subset_closedBall hz⟩)).trans
      (mul_le_mul_of_nonneg_left (f.norm_coe_le_norm ⟨z, harrisNegativeBallSet_subset_closedBall hz⟩)
        (norm_nonneg _))
    calc
      _ ≤ ballDensity z * (‖W.toFun z‖ * ‖f‖) ^ 2 := by gcongr
      _ = (ballDensity z * ‖W.toFun z‖ ^ 2) * ‖f‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (W.norm_sq_mul_density_le z hz) (sq_nonneg _)

private theorem integrable_density_weighted_sq (f : C(D, F)) :
    Integrable (fun z => (ENNReal.ofReal (ballDensity z)).toReal *
      ‖ballWeightedFunction W f z‖ ^ 2) μ₀ := by
  refine (integrable_const (↑W.bound * ‖f‖ ^ 2 : ℝ)).mono' ?_ ?_
  · exact measurable_ballDensity.ennreal_ofReal.ennreal_toReal.aestronglyMeasurable.mul
      (((continuousOn_ballWeightedFunction W f).aestronglyMeasurable
        measurableSet_harrisNegativeBallSet).norm.pow 2)
  · simpa only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))]
      using ae_density_weighted_sq_le W f

theorem memLp_ballWeightedFunction (f : C(D, F)) :
    MemLp (ballWeightedFunction W f) 2 (ballMeasure r) := by
  have hf : AEStronglyMeasurable (ballWeightedFunction W f) (ballMeasure r) :=
    ((continuousOn_ballWeightedFunction W f).aestronglyMeasurable
    measurableSet_harrisNegativeBallSet).mono_ac (withDensity_absolutelyContinuous _ _)
  rw [memLp_two_iff_integrable_sq_norm hf, ballMeasure,
    integrable_withDensity_iff_integrable_smul' measurable_ballDensity.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integrable_density_weighted_sq W f

private def ballWeightedToLpLinear : C(D, F) →ₗ[ℂ] Lp F 2 (ballMeasure r) where
  toFun f := (memLp_ballWeightedFunction W f).toLp _
  map_add' f g := by
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    filter_upwards [ae_mem_harrisNegativeBallSet] with z hz
    simp only [ballWeightedFunction_apply_of_mem W _ (harrisNegativeBallSet_subset_closedBall hz),
      ContinuousMap.add_apply, Pi.add_apply, map_add]
  map_smul' c f := by
    change (memLp_ballWeightedFunction W (c • f)).toLp _ =
      c • (memLp_ballWeightedFunction W f).toLp _
    rw [← MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    filter_upwards [ae_mem_harrisNegativeBallSet] with z hz
    simp only [ballWeightedFunction_apply_of_mem W _ (harrisNegativeBallSet_subset_closedBall hz),
      ContinuousMap.smul_apply, Pi.smul_apply, map_smul]

/-- Multiplication by a ball weight maps the uniform norm on the closed ball
continuously into the invariant `L²` norm. -/
def ballWeightedToLp : C(D, F) →L[ℂ] Lp F 2 (ballMeasure r) :=
  (ballWeightedToLpLinear W).mkContinuous (Real.sqrt (Measure.real μ₀ Set.univ * W.bound)) (by
    intro f
    change ‖(memLp_ballWeightedFunction W f).toLp _‖ ≤ _
    rw [Lp.norm_toLp]
    change lpNorm (ballWeightedFunction W f) 2 (ballMeasure r) ≤ _
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp)
      (memLp_ballWeightedFunction W f).aestronglyMeasurable]
    have hb := integral_mono_ae (integrable_density_weighted_sq W f)
      (integrable_const _) (ae_density_weighted_sq_le W f)
    have hi : ∫ z, ‖ballWeightedFunction W f z‖ ^ 2 ∂ballMeasure r ≤
        (Measure.real μ₀ Set.univ * W.bound) * ‖f‖ ^ 2 := by
      rw [ballMeasure, integral_withDensity_eq_integral_toReal_smul
        measurable_ballDensity.ennreal_ofReal (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      rwa [integral_const, smul_eq_mul, ← mul_assoc] at hb
    rw [ENNReal.toReal_ofNat, ← one_div (2 : ℝ), ← Real.sqrt_eq_rpow]
    simp only [Real.rpow_two]
    exact (Real.sqrt_le_sqrt hi).trans_eq (by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg f)]))

theorem coeFn_ballWeightedToLp (f : C(D, F)) :
    ballWeightedToLp W f =ᵐ[ballMeasure r] ballWeightedFunction W f :=
  (memLp_ballWeightedFunction W f).coeFn_toLp

/-- The coordinate functions on the closed ball. -/
def ballCoordinate (i : Fin r) : C(D, ℂ) :=
  ⟨fun z => z.val i, (continuous_apply i).comp continuous_subtype_val⟩

/-- A scalar polynomial on the closed ball acting on a constant vector. -/
def ballPolynomialVector (p : MvPolynomial (Fin r) ℂ) (v : F) : C(D, F) :=
  ⟨fun z => (MvPolynomial.aeval ballCoordinate p : C(D, ℂ)) z • v,
    (MvPolynomial.aeval ballCoordinate p : C(D, ℂ)).continuous.smul continuous_const⟩

/-- The submodule spanned by the polynomial vectors on the closed ball. -/
def ballPolynomials (r : ℕ) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] :
    Submodule ℂ C(HarrisClosedBall r, F) :=
  Submodule.span ℂ (Set.range fun pv : MvPolynomial (Fin r) ℂ × F =>
    ballPolynomialVector pv.1 pv.2)

/-- The closure, in the invariant `L²` norm, of the weighted polynomial vectors. -/
def ballPolynomialSpace : Submodule ℂ (Lp F 2 (ballMeasure r)) :=
  ((ballPolynomials r F).map (ballWeightedToLp W).toLinearMap).topologicalClosure

end Langlands.Shimura

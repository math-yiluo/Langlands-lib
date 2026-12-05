import Langlands.Shimura.Unitary.HarrisBallCocycle
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Complex

/-! # The invariant measure on the negative-line ball

The measure `(1 − |z|²)^{−(r+1)} dV(z)` on the open ball `|z| < 1` of `ℂ^r` (`ballMeasure`)
is preserved by every fractional map `z ↦ a · z` of a matrix `a` preserving the signature
form. The proof is the change of variables formula: the real Jacobian of `z ↦ a · z` is
`|j(a, z)|^{−2(r+1)}` and `1 − |a · z|² = (1 − |z|²)/|j(a, z)|²`. -/

noncomputable section

open Matrix MeasureTheory

open scoped ENNReal

set_option autoImplicit false

namespace Langlands.Shimura

variable {r : ℕ}

local notation "V" => (Fin r → ℂ)
local notation "A" => Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ

/-! ### Matrices preserving the form -/

theorem det_ne_zero_of_preserves {a : A}
    (ha : star a * signatureMatrix (r + 1) r * a = signatureMatrix (r + 1) r) : a.det ≠ 0 := by
  intro h0
  have := normSq_det_eq_one ha
  rw [h0, map_zero] at this
  exact zero_ne_one this

theorem inv_preserves {a : A}
    (ha : star a * signatureMatrix (r + 1) r * a = signatureMatrix (r + 1) r) :
    star a⁻¹ * signatureMatrix (r + 1) r * a⁻¹ = signatureMatrix (r + 1) r := by
  have hu : IsUnit a.det := (det_ne_zero_of_preserves ha).isUnit
  calc star a⁻¹ * signatureMatrix (r + 1) r * a⁻¹
      = star a⁻¹ * (star a * signatureMatrix (r + 1) r * a) * a⁻¹ := by rw [ha]
    _ = star (a * a⁻¹) * signatureMatrix (r + 1) r * (a * a⁻¹) := by
        rw [star_mul]; simp only [Matrix.mul_assoc]
    _ = signatureMatrix (r + 1) r := by
        rw [mul_nonsing_inv a hu, star_one, Matrix.one_mul, Matrix.mul_one]

theorem measurableSet_harrisNegativeBallSet : MeasurableSet (harrisNegativeBallSet r) :=
  (isOpen_harrisNegativeBallSet r).measurableSet

theorem harrisBallCoordinates_mem {a : A}
    (ha : star a * signatureMatrix (r + 1) r * a = signatureMatrix (r + 1) r) {z : V}
    (hz : z ∈ harrisNegativeBallSet r) :
    harrisBallCoordinates (a, z) ∈ harrisNegativeBallSet r := by
  rw [mem_harrisNegativeBallSet_iff] at hz ⊢
  have h := ballDenom_ne_zero ha hz
  have he := one_sub_ballNormSq_harrisBallCoordinates ha h
  have hn : 0 < Complex.normSq (ballDenom a z) := Complex.normSq_pos.mpr h
  have : 0 < (1 - harrisBallNormSq z) / Complex.normSq (ballDenom a z) := div_pos (by linarith) hn
  linarith

theorem harrisBallCoordinates_inv_harrisBallCoordinates {a : A}
    (ha : star a * signatureMatrix (r + 1) r * a = signatureMatrix (r + 1) r) {z : V}
    (hz : z ∈ harrisNegativeBallSet r) :
    harrisBallCoordinates (a⁻¹, harrisBallCoordinates (a, z)) = z := by
  have h := ballDenom_ne_zero ha ((mem_harrisNegativeBallSet_iff z).mp hz)
  rw [← harrisBallCoordinates_mul ((mem_harrisBallCoordinateDomain_iff a z).mpr h),
    nonsing_inv_mul a (det_ne_zero_of_preserves ha).isUnit, harrisBallCoordinates_one]

theorem injOn_harrisBallCoordinates {a : A}
    (ha : star a * signatureMatrix (r + 1) r * a = signatureMatrix (r + 1) r) :
    Set.InjOn (fun z => harrisBallCoordinates (a, z)) (harrisNegativeBallSet r) := by
  intro z hz w hw hzw
  rw [← harrisBallCoordinates_inv_harrisBallCoordinates ha hz,
    ← harrisBallCoordinates_inv_harrisBallCoordinates ha hw]
  exact congrArg (fun y => harrisBallCoordinates (a⁻¹, y)) hzw

theorem image_harrisBallCoordinates {a : A}
    (ha : star a * signatureMatrix (r + 1) r * a = signatureMatrix (r + 1) r) :
    (fun z => harrisBallCoordinates (a, z)) '' harrisNegativeBallSet r =
      harrisNegativeBallSet r := by
  apply Set.Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    exact harrisBallCoordinates_mem ha hz
  · intro y hy
    refine ⟨harrisBallCoordinates (a⁻¹, y), harrisBallCoordinates_mem (inv_preserves ha) hy, ?_⟩
    have := harrisBallCoordinates_inv_harrisBallCoordinates (inv_preserves ha) hy
    rwa [Matrix.nonsing_inv_nonsing_inv a (det_ne_zero_of_preserves ha).isUnit] at this

/-! ### The real Jacobian -/

/-- The real Jacobian determinant of `z ↦ a · z` is `|j(a, z)|^{−2(r+1)}`. -/
theorem det_restrictScalars_ballDerivative {a : A}
    (ha : star a * signatureMatrix (r + 1) r * a = signatureMatrix (r + 1) r) {z : V}
    (h : ballDenom a z ≠ 0) :
    (((ballDenom a z)⁻¹ •
        LinearMap.toContinuousLinearMap (Matrix.toLin' (ballFactor a z))).restrictScalars ℝ).det =
      (Complex.normSq (ballDenom a z))⁻¹ ^ (r + 1) := by
  have hJ := det_ballFactor_mul_ballDenom h
  have hn := normSq_det_eq_one ha
  have hcoe : ((((ballDenom a z)⁻¹ •
      LinearMap.toContinuousLinearMap (Matrix.toLin' (ballFactor a z))).restrictScalars ℝ :
        V →L[ℝ] V) : V →ₗ[ℝ] V) =
      ((ballDenom a z)⁻¹ • Matrix.toLin' (ballFactor a z)).restrictScalars ℝ := rfl
  rw [ContinuousLinearMap.det, hcoe, LinearMap.det_restrictScalars, Algebra.norm_complex_apply,
    LinearMap.det_smul, LinearMap.det_toLin', Module.finrank_fin_fun, map_mul, map_pow,
    map_inv₀]
  have hdet : (ballFactor a z).det = a.det / ballDenom a z := by
    rw [← hJ, mul_div_assoc, div_self h, mul_one]
  rw [hdet, map_div₀, hn, pow_succ]
  ring

theorem hasFDerivAt_harrisBallCoordinates_real {a : A} {z : V} (h : ballDenom a z ≠ 0) :
    HasFDerivAt (fun w => harrisBallCoordinates (a, w))
      (((ballDenom a z)⁻¹ •
        LinearMap.toContinuousLinearMap (Matrix.toLin' (ballFactor a z))).restrictScalars ℝ) z :=
  (hasFDerivAt_harrisBallCoordinates h).restrictScalars ℝ

/-! ### The invariant measure -/

/-- The density `(1 − |z|²)^{−(r+1)}` of the invariant measure. -/
def ballDensity (z : V) : ℝ := (1 - harrisBallNormSq z)⁻¹ ^ (r + 1)

theorem measurable_ballDensity : Measurable (ballDensity : V → ℝ) := by
  unfold ballDensity
  exact ((continuous_const.sub continuous_harrisBallNormSq).measurable.inv).pow_const _

/-- The invariant measure `(1 − |z|²)^{−(r+1)} dV(z)` on the ball, zero outside the ball. -/
def ballMeasure (r : ℕ) : Measure (Fin r → ℂ) :=
  (volume.restrict (harrisNegativeBallSet r)).withDensity fun z => ENNReal.ofReal (ballDensity z)

instance : SigmaFinite (ballMeasure r) := by
  unfold ballMeasure
  infer_instance

theorem ballMeasure_apply {s : Set V} (hs : MeasurableSet s) :
    ballMeasure r s = ∫⁻ z in s ∩ harrisNegativeBallSet r, ENNReal.ofReal (ballDensity z) := by
  rw [ballMeasure, withDensity_apply _ hs, Measure.restrict_restrict hs]

theorem lintegral_ballMeasure {g : V → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, g z ∂ballMeasure r =
      ∫⁻ z in harrisNegativeBallSet r, ENNReal.ofReal (ballDensity z) * g z := by
  rw [ballMeasure, lintegral_withDensity_eq_lintegral_mul _ measurable_ballDensity.ennreal_ofReal hg]
  rfl

/-- The invariant measure is concentrated on the ball. -/
theorem ballMeasure_compl : ballMeasure r (harrisNegativeBallSet r)ᶜ = 0 := by
  rw [ballMeasure_apply measurableSet_harrisNegativeBallSet.compl, Set.compl_inter_self,
    Measure.restrict_empty, lintegral_zero_measure]

theorem one_le_ballDensity {z : V} (hz : z ∈ harrisNegativeBallSet r) : 1 ≤ ballDensity z := by
  rw [mem_harrisNegativeBallSet_iff] at hz
  have h0 := harrisBallNormSq_nonneg z
  unfold ballDensity
  apply one_le_pow₀
  rw [one_le_inv₀ (by linarith)]
  linarith

theorem continuousOn_ballDensity :
    ContinuousOn (ballDensity : V → ℝ) (harrisNegativeBallSet r) := by
  unfold ballDensity
  refine ContinuousOn.pow (ContinuousOn.inv₀ (continuous_const.sub continuous_harrisBallNormSq).continuousOn
    fun z hz => ?_) _
  rw [mem_harrisNegativeBallSet_iff] at hz
  exact sub_ne_zero.mpr hz.ne'

theorem volume_le_ballMeasure {s : Set V} (hs : MeasurableSet s)
    (hsB : s ⊆ harrisNegativeBallSet r) : volume s ≤ ballMeasure r s := by
  rw [ballMeasure_apply hs, Set.inter_eq_left.mpr hsB]
  calc volume s = ∫⁻ _ in s, 1 := (setLIntegral_one s).symm
    _ ≤ _ := setLIntegral_mono' hs fun z hz => by
        rw [ENNReal.one_le_ofReal]
        exact one_le_ballDensity (hsB hz)

/-- Compact subsets of the ball have finite invariant measure. -/
theorem ballMeasure_lt_top_of_isCompact {K : Set V} (hK : IsCompact K)
    (hKB : K ⊆ harrisNegativeBallSet r) : ballMeasure r K < ⊤ := by
  rw [ballMeasure_apply hK.measurableSet, Set.inter_eq_left.mpr hKB]
  exact setLIntegral_lt_top_of_bddAbove (f := fun z => (ballDensity z).toNNReal)
    hK.measure_lt_top.ne
    ((hK.image_of_continuousOn (continuous_real_toNNReal.comp_continuousOn
      (continuousOn_ballDensity.mono hKB))).bddAbove)

/-- Nonempty open subsets of the ball have positive invariant measure. -/
theorem ballMeasure_pos_of_isOpen {U : Set V} (hU : IsOpen U) (hne : U.Nonempty)
    (hUB : U ⊆ harrisNegativeBallSet r) : 0 < ballMeasure r U :=
  lt_of_lt_of_le (hU.measure_pos volume hne) (volume_le_ballMeasure hU.measurableSet hUB)

theorem measurable_harrisBallCoordinates (a : A) :
    Measurable (fun z : V => harrisBallCoordinates (a, z)) := by
  have hc : Continuous fun z : V => a *ᵥ ballColumn z := by
    unfold ballColumn
    fun_prop
  refine measurable_pi_iff.mpr fun i => ?_
  simp only [harrisBallCoordinates_apply, ballDenom]
  exact ((continuous_apply _).comp hc).measurable.div ((continuous_apply _).comp hc).measurable

/-- The density transforms by the inverse of the real Jacobian. -/
theorem ballDensity_harrisBallCoordinates {a : A}
    (ha : star a * signatureMatrix (r + 1) r * a = signatureMatrix (r + 1) r) {z : V}
    (hz : z ∈ harrisNegativeBallSet r) :
    ENNReal.ofReal |(((ballDenom a z)⁻¹ •
        LinearMap.toContinuousLinearMap (Matrix.toLin' (ballFactor a z))).restrictScalars ℝ).det| *
      ENNReal.ofReal (ballDensity (harrisBallCoordinates (a, z))) =
      ENNReal.ofReal (ballDensity z) := by
  have hz' := (mem_harrisNegativeBallSet_iff z).mp hz
  have h := ballDenom_ne_zero ha hz'
  have hn : 0 < Complex.normSq (ballDenom a z) := Complex.normSq_pos.mpr h
  have hu : 0 < 1 - harrisBallNormSq z := by linarith
  rw [← ENNReal.ofReal_mul (abs_nonneg _), det_restrictScalars_ballDerivative ha h,
    abs_of_pos (pow_pos (inv_pos.mpr hn) _)]
  congr 1
  unfold ballDensity
  rw [one_sub_ballNormSq_harrisBallCoordinates ha h, ← mul_pow]
  congr 1
  field_simp

/-- Fractional maps of form-preserving matrices preserve the invariant measure. -/
theorem measurePreserving_harrisBallCoordinates {a : A}
    (ha : star a * signatureMatrix (r + 1) r * a = signatureMatrix (r + 1) r) :
    MeasurePreserving (fun z => harrisBallCoordinates (a, z)) (ballMeasure r) (ballMeasure r) := by
  refine ⟨measurable_harrisBallCoordinates a, ?_⟩
  ext t ht
  have hB := measurableSet_harrisNegativeBallSet (r := r)
  have hpre := measurable_harrisBallCoordinates a ht
  have hcv := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hB
    (fun z hz => (hasFDerivAt_harrisBallCoordinates_real
      (ballDenom_ne_zero ha ((mem_harrisNegativeBallSet_iff z).mp hz))).hasFDerivWithinAt)
    (injOn_harrisBallCoordinates ha) (t.indicator fun z => ENNReal.ofReal (ballDensity z))
  rw [image_harrisBallCoordinates ha] at hcv
  rw [Measure.map_apply (measurable_harrisBallCoordinates a) ht, ballMeasure,
    withDensity_apply _ ht, withDensity_apply _ hpre, ← lintegral_indicator ht,
    ← lintegral_indicator hpre, hcv]
  refine setLIntegral_congr_fun hB fun z hz => ?_
  by_cases hft : harrisBallCoordinates (a, z) ∈ t
  · rw [Set.indicator_of_mem (show z ∈ (fun z => harrisBallCoordinates (a, z)) ⁻¹' t from hft),
      Set.indicator_of_mem hft,
      ballDensity_harrisBallCoordinates ha hz]
  · rw [Set.indicator_of_notMem
        (show z ∉ (fun z => harrisBallCoordinates (a, z)) ⁻¹' t from hft),
      Set.indicator_of_notMem hft, mul_zero]

end Langlands.Shimura

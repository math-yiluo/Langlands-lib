import Langlands.Representation.Shahidi.RectangularExchangeHaar
import Langlands.Representation.Shahidi.EqualRankExchangeMeasure
import Langlands.Representation.RankinSelberg.RankOneMatrixFunctionalEquationComparisonGLAdditive

/-! # The multiplicative Haar measure on the square pivot -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory RankinSelberg
open scoped NNReal ENNReal

universe uF uX

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
private local instance fieldT2 : T2Space F.Carrier := (T).fieldT2
private local instance fieldSecondCountable : SecondCountableTopology F.Carrier := (T).secondCountableTopology
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel F.Carrier
private local instance fieldBorel : BorelSpace F.Carrier := ⟨rfl⟩
private local instance glSecondCountable (k : ℕ) :
    SecondCountableTopology (GeneralLinear k F.Carrier) := (T).generalLinearSecondCountableTopology k
private local instance glLocallyCompact (k : ℕ) :
    LocallyCompactSpace (GeneralLinear k F.Carrier) := (T).generalLinearLocallyCompactSpace k
private local instance glMeasurable (k : ℕ) : MeasurableSpace (GeneralLinear k F.Carrier) := borel _
private local instance glBorel (k : ℕ) : BorelSpace (GeneralLinear k F.Carrier) := ⟨rfl⟩

variable (m : ℕ)

local notation "r" => (m + 1)
local notation "G" => GeneralLinear (m + 1) F.Carrier
local notation "Mat" => Matrix (Fin (m + 1)) (Fin (m + 1)) F.Carrier

/-- Haar measure on the actual square pivot from the supplied scalar
additive measure. -/
abbrev rectangularExchangePivotHaar (ν : AdditiveHaarMeasure F.Carrier) : Measure G :=
  equalRankExchangeHaar F m (rectangularMeasure ν r r)

/-- The pivot Haar measure is a positive multiple of the canonical Haar measure. -/
theorem rectangularExchangePivotHaar_eq_smul (ν : AdditiveHaarMeasure F.Carrier) :
    rectangularExchangePivotHaar F m ν =
      GLDeterminantDensity.rectangularHaarScalar F ν m • generalLinearHaar F.Carrier m :=
  GLDeterminantDensity.weightedRestriction_eq_rectangularHaarScalar F ν m

theorem rectangularExchangePivotHaar_sFinite (ν : AdditiveHaarMeasure F.Carrier) :
    SFinite (rectangularExchangePivotHaar F m ν) := by
  rw [rectangularExchangePivotHaar_eq_smul]
  infer_instance

/-- The passage to the invertible square pivot commutes with adjoining a
parameter, retaining the mixed product integral and genuine integrability. -/
theorem rectangularExchange_integral_pivot {U : Type uX} [MeasurableSpace U] (μU : Measure U)
    [SFinite μU] (ν : AdditiveHaarMeasure F.Carrier) (f : U × Mat → ℂ)
    (hf : ∀ x : U × Mat, x.2 ∉ Set.range (Units.val : G → Mat) → f x = 0) :
    let μ := rectangularMeasure ν r r
    let η := rectangularExchangePivotHaar F m ν
    let k (x : U × G) := equalRankDeterminantDensity F m x.2 • f (x.1, x.2.val)
    (Integrable f (μU.prod μ) ↔ Integrable k (μU.prod η)) ∧
      (∫ x, f x ∂μU.prod μ) = ∫ x, k x ∂μU.prod η := by
  dsimp only
  let μ := rectangularMeasure ν r r
  let η := rectangularExchangePivotHaar F m ν
  let S := Set.range (Units.val : G → Mat)
  have hS : MeasurableSet S := (isOpenEmbedding_generalLinear_val (K := F.Carrier) r).isOpen_range.measurableSet
  let : SFinite η := rectangularExchangePivotHaar_sFinite F m ν
  have hrestr : μU.prod (μ.restrict S) = (μU.prod μ).restrict (Set.univ ×ˢ S) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hind : (Set.univ ×ˢ S).indicator f = f := by
    funext x
    by_cases h : x.2 ∈ S
    · have h' : x ∈ (Set.univ : Set U) ×ˢ S := ⟨Set.mem_univ _, h⟩
      exact Set.indicator_of_mem h' _
    · exact (Set.indicator_of_notMem (fun hx => h hx.2) _).trans (hf x h).symm
  have hI := GLDeterminantDensity.integrable_prod_forwardWeight_iff_of_eq_smul r (T).normalizedAbsHom
    (T).continuous_normalizedAbsHom μU μ η 1 zero_lt_one (by rw [one_smul]) f
  have hE := GLDeterminantDensity.integral_prod_forwardWeight_of_eq_smul r (T).normalizedAbsHom
    (T).continuous_normalizedAbsHom μU μ η 1 zero_lt_one (by rw [one_smul]) f
  change Integrable (fun x : U × G => equalRankDeterminantDensity F m x.2 • f (x.1, x.2.val))
    (μU.prod η) ↔ Integrable f (μU.prod (μ.restrict S)) at hI
  rw [hrestr] at hI
  change Integrable (fun x : U × G => equalRankDeterminantDensity F m x.2 • f (x.1, x.2.val))
    (μU.prod η) ↔ IntegrableOn f (Set.univ ×ˢ S) (μU.prod μ) at hI
  rw [← integrable_indicator_iff (MeasurableSet.univ.prod hS), hind] at hI
  rw [inv_one, one_smul, hrestr, ← integral_indicator (MeasurableSet.univ.prod hS), hind] at hE
  exact ⟨hI.symm, hE.symm⟩

variable (d : ℕ)

local notation "c" => (d + 1)
local notation "bRank" => (d + 1 + (m + 1))

private theorem rectangularExchangeWeight_eq (s : ℂ) (g : G) :
    rectangularExchangeWeight F m d s g =
      ((T).determinantComplexPower r (-((bRank : ℂ) / 2) + (-s - (r : ℂ) / 2)) g : ℂ) := by
  let x := (T).determinantNorm r g
  let y := (T).determinantNorm r g⁻¹
  have hn : ((((x : ℝ≥0) : ℝ) : ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by exact_mod_cast x.ne_zero)
  have h := sqrt_mul_cpow_mul_cpow y x r bRank 0 (-s)
  rw [Complex.cpow_zero, one_mul, zero_add] at h
  simp only [Nat.cast_add, Nat.cast_one] at h
  have hi : (T).determinantComplexPower r ((bRank : ℂ) / 2) g⁻¹ =
      (T).determinantComplexPower r (-((bRank : ℂ) / 2)) g := by
    rw [map_inv, (T).determinantComplexPower_neg, MonoidHom.inv_apply]
  have hi' := congrArg (fun z : ℂˣ => (z : ℂ)) hi
  simp only [(T).determinantComplexPower_apply] at hi'
  change ((((y : ℝ≥0) : ℝ) : ℂ) ^ ((bRank : ℂ) / 2)) =
    ((((x : ℝ≥0) : ℝ) : ℂ) ^ (-((bRank : ℂ) / 2))) at hi'
  rw [hi', ← Complex.cpow_add _ _ hn] at h
  simpa only [rectangularExchangeWeight, (T).determinantComplexPower_apply, x, y] using h

/-- The square additive density and the affine factor combine with the
source weight to give the complementary JPSS exponent `c/2 - s`. -/
theorem rectangularExchangeWeight_mul_density (s : ℂ) (g : G) :
    (((equalRankDeterminantDensity F m g : ℝ) : ℂ) *
      ((((T).determinantNorm r g : ℝ≥0) ^ c : ℝ) : ℂ)) * rectangularExchangeWeight F m d s g =
        ((T).determinantComplexPower r ((c : ℂ) / 2 - s) g : ℂ) := by
  let x := (T).determinantNorm r g
  let z : ℂ := (((x : ℝ≥0) : ℝ) : ℂ)
  have hn : z ≠ 0 := Complex.ofReal_ne_zero.mpr (by exact_mod_cast x.ne_zero)
  have hD : equalRankDeterminantDensity F m g = (x : ℝ≥0) ^ r := rfl
  rw [hD, rectangularExchangeWeight_eq F m d s, (T).determinantComplexPower_apply,
    (T).determinantComplexPower_apply]
  simp only [NNReal.coe_pow, Complex.ofReal_pow]
  change (z ^ r * z ^ c) * z ^ (-((bRank : ℂ) / 2) + (-s - (r : ℂ) / 2)) = _
  rw [← Complex.cpow_natCast z r, ← Complex.cpow_natCast z c,
    ← Complex.cpow_add _ _ hn, ← Complex.cpow_add _ _ hn]
  congr 1
  push_cast
  ring

end Langlands.Shahidi

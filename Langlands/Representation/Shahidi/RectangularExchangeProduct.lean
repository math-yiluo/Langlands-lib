import Langlands.Representation.Shahidi.RectangularExchangePivot

/-! # Product integration in the rectangular affine substitution -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory RankinSelberg
open scoped NNReal ENNReal

universe uF

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
private local instance fieldT2 : T2Space F.Carrier := (T).fieldT2
private local instance fieldSecondCountable : SecondCountableTopology F.Carrier := (T).secondCountableTopology
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel F.Carrier
private local instance fieldBorel : BorelSpace F.Carrier := ⟨rfl⟩
private local instance matrixSecondCountable (a b : ℕ) :
    SecondCountableTopology (Matrix (Fin a) (Fin b) F.Carrier) :=
  inferInstanceAs (SecondCountableTopology (Fin a → Fin b → F.Carrier))
private local instance matrixBorel (a b : ℕ) : BorelSpace (Matrix (Fin a) (Fin b) F.Carrier) :=
  inferInstanceAs (BorelSpace (Fin a → Fin b → F.Carrier))
private local instance glSecondCountable (k : ℕ) :
    SecondCountableTopology (GeneralLinear k F.Carrier) := (T).generalLinearSecondCountableTopology k
private local instance glMeasurable (k : ℕ) : MeasurableSpace (GeneralLinear k F.Carrier) := borel _
private local instance glBorel (k : ℕ) : BorelSpace (GeneralLinear k F.Carrier) := ⟨rfl⟩

variable (m d : ℕ)

local notation "r" => (m + 1)
local notation "c" => (d + 1)
local notation "bRank" => (d + 1 + (m + 1))
local notation "G" => GeneralLinear (m + 1) F.Carrier
local notation "YMat" => Matrix (Fin (d + 1)) (Fin (m + 1)) F.Carrier
local notation "XMat" => Matrix (Fin (m + 1)) (Fin (d + 1)) F.Carrier
local notation "Mat" => Matrix (Fin (m + 1)) (Fin (m + 1)) F.Carrier
local notation "Front" => Matrix (Fin (d + 1 + (m + 1))) (Fin (m + 1)) F.Carrier
local notation "w₀" => blockWeyl c r F.Carrier

private theorem continuous_joinRows {a b k : ℕ} :
    Continuous (fun z : Matrix (Fin a) (Fin k) F.Carrier × Matrix (Fin b) (Fin k) F.Carrier =>
      exchangeJoinRows z.1 z.2) := by
  apply continuous_pi
  intro i
  induction i using Fin.addCases with
  | left i =>
    have he : (fun z : Matrix (Fin a) (Fin k) F.Carrier × Matrix (Fin b) (Fin k) F.Carrier =>
        exchangeJoinRows z.1 z.2 (i.castAdd b)) = fun z => z.1 i := by
      funext z j
      exact exchangeJoinRows_left z.1 z.2 i j
    rw [he]
    exact (continuous_apply i).comp continuous_fst
  | right i =>
    have he : (fun z : Matrix (Fin a) (Fin k) F.Carrier × Matrix (Fin b) (Fin k) F.Carrier =>
        exchangeJoinRows z.1 z.2 (i.natAdd a)) = fun z => z.2 i := by
      funext z j
      exact exchangeJoinRows_right z.1 z.2 i j
    rw [he]
    exact (continuous_apply i).comp continuous_snd

/-- The change of variables is jointly continuous with the invertible
pivot as a parameter. -/
theorem continuous_rectangularExchangeAffineEquiv (X : XMat) :
    Continuous (fun x : G × (YMat × Mat) => rectangularExchangeAffineEquiv F m d x.1 X x.2) := by
  have hInv : Continuous (fun x : G × (YMat × Mat) => (x.1⁻¹).val) :=
    Units.continuous_val.comp continuous_fst.inv
  have hY : Continuous (fun x : G × (YMat × Mat) => x.2.1 * (x.1⁻¹).val) :=
    continuous_snd.fst.matrix_mul hInv
  have hB : Continuous (fun x : G × (YMat × Mat) => x.2.2 + (x.1⁻¹).val + X * (x.2.1 * (x.1⁻¹).val)) :=
    (continuous_snd.snd.add hInv).add (continuous_const.matrix_mul hY)
  have he : (fun x : G × (YMat × Mat) => rectangularExchangeAffineEquiv F m d x.1 X x.2) =
      fun x => (w₀⁻¹).val * exchangeJoinRows (-(x.2.1 * (x.1⁻¹).val))
        (x.2.2 + (x.1⁻¹).val + X * (x.2.1 * (x.1⁻¹).val)) := by
    funext x
    rcases x with ⟨g, Y, B⟩
    simp only [rectangularExchangeAffineEquiv_apply, rectangularExchangeLower, Matrix.mul_assoc]
  rw [he]
  exact continuous_const.matrix_mul ((continuous_joinRows F).comp (hY.neg.prodMk hB))

/-- An integrand in the invertible square pivot and the two affine variables,
with the cutoff expressed in the new rectangular coordinate. -/
def rectangularExchangeAffineIntegrand (X : XMat) (a : G → ℂ) (k : Front → ℂ)
    (x : (YMat × Mat) × G) : ℂ :=
  a x.2 * k (rectangularExchangeAffineEquiv F m d x.2 X x.1)

variable (ν : AdditiveHaarMeasure F.Carrier)

local notation "η" => rectangularExchangePivotHaar F m ν
set_option quotPrecheck false in
local notation "μprod" => (rectangularMeasure ν c r).prod (rectangularMeasure ν r r)
local notation "μF" => rectangularMeasure ν bRank r
set_option quotPrecheck false in
local notation "δ[" g "]" => ((T).determinantNorm r g : ℝ≥0) ^ c

private theorem rectangularExchange_affine_inner_norm (X : XMat) (a : G → ℂ) (k : Front → ℂ)
    (g : G) :
    (∫ y : YMat × Mat, ‖a g * k (rectangularExchangeAffineEquiv F m d g X y)‖ ∂μprod) =
      ‖((δ[g] : ℝ) : ℂ) * a g‖ * ∫ z, ‖k z‖ ∂μF := by
  simp only [norm_mul, integral_const_mul]
  rw [← integral_map_equiv (rectangularExchangeAffineEquiv F m d g X) (fun z => ‖k z‖),
    map_rectangularExchangeAffineEquiv, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  push_cast
  ring

set_option maxHeartbeats 3200000 in
/-- The affine product integral factors into the scalar cutoff integral
and the weighted pivot integral. The hypotheses give joint absolute
integrability in the three variables before the substitutions. -/
theorem rectangularExchange_affine_productIntegral (X : XMat) (a : G → ℂ) (k : Front → ℂ)
    (ha : Measurable a) (hkm : Measurable k) (hk : Integrable k μF)
    (hI : Integrable (fun g => ((δ[g] : ℝ) : ℂ) * a g) η) :
    Integrable (rectangularExchangeAffineIntegrand F m d X a k) ((μprod).prod η) ∧
      (∫ x, rectangularExchangeAffineIntegrand F m d X a k x ∂(μprod).prod η) =
        (∫ g, ((δ[g] : ℝ) : ℂ) * a g ∂η) * ∫ z, k z ∂μF := by
  let : SFinite η := rectangularExchangePivotHaar_sFinite F m ν
  let A (x : G × (YMat × Mat)) := a x.1 * k (rectangularExchangeAffineEquiv F m d x.1 X x.2)
  have hAm : Measurable A := (ha.comp measurable_fst).mul
    (hkm.comp (continuous_rectangularExchangeAffineEquiv F m d X).measurable)
  have hJ (g : G) : Integrable (fun y => A (g, y)) μprod := by
    let e := rectangularExchangeAffineEquiv F m d g X
    have hmap : Integrable k ((μprod).map e) := by
      rw [show (μprod).map e = δ[g] • μF from map_rectangularExchangeAffineEquiv F m d ν g X]
      exact hk.smul_measure ENNReal.coe_ne_top
    exact ((integrable_map_equiv e k).1 hmap).const_mul (a g)
  have hN : Integrable (fun g => ∫ y, ‖A (g, y)‖ ∂μprod) η := by
    simp_rw [A, rectangularExchange_affine_inner_norm F m d ν X a k]
    exact hI.norm.mul_const _
  have h : Integrable A ((η).prod μprod) :=
    (integrable_prod_iff hAm.aestronglyMeasurable).mpr ⟨Filter.Eventually.of_forall hJ, hN⟩
  have hi : Integrable (rectangularExchangeAffineIntegrand F m d X a k) ((μprod).prod η) :=
    Measure.measurePreserving_swap.integrable_comp_of_integrable h
  refine ⟨hi, ?_⟩
  rw [integral_prod_symm _ hi]
  simp only [rectangularExchangeAffineIntegrand, integral_const_mul, integral_rectangularExchangeAffineEquiv]
  rw [← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [] with g
  push_cast
  ring

end Langlands.Shahidi

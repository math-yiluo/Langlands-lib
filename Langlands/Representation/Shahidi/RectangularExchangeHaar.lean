import Langlands.Representation.Shahidi.RectangularExchangeSections
import Langlands.Representation.RankinSelberg.UnequalRankBlockZeroContinuedFormsProof
import Langlands.HarmonicAnalysis.PadicRectangularHaarScalingProof

/-! # The affine Haar change of variables for the rectangular exchange -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory RankinSelberg
open scoped NNReal ENNReal

universe uF

section Splits

variable {F : Type uF} [MeasurableSpace F] {r c t : ℕ}

/-- The row join as a measurable equivalence. -/
def exchangeJoinRowsEquiv :
    Matrix (Fin c) (Fin r) F × Matrix (Fin t) (Fin r) F ≃ᵐ Matrix (Fin (c + t)) (Fin r) F :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin c ⊕ Fin t => Fin r → F)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ => Fin r → F) finSumFinEquiv)

/-- The column join as a measurable equivalence. -/
def exchangeJoinColumnsEquiv :
    Matrix (Fin r) (Fin c) F × Matrix (Fin r) (Fin t) F ≃ᵐ Matrix (Fin r) (Fin (c + t)) F :=
  (MeasurableEquiv.arrowProdEquivProdArrow _ _ _).symm.trans
    (MeasurableEquiv.piCongrRight fun _ : Fin r =>
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin c ⊕ Fin t => F)).symm.trans
        (MeasurableEquiv.piCongrLeft (fun _ => F) finSumFinEquiv))

@[simp] theorem exchangeJoinRowsEquiv_apply (Y : Matrix (Fin c) (Fin r) F)
    (H : Matrix (Fin t) (Fin r) F) : exchangeJoinRowsEquiv (Y, H) = exchangeJoinRows Y H := by
  apply (exchangeJoinRowsEquiv (F := F) (c := c) (t := t) (r := r)).symm.injective
  rw [MeasurableEquiv.symm_apply_apply]
  symm
  apply Prod.ext
  · funext i j
    exact exchangeJoinRows_left Y H i j
  · funext i j
    exact exchangeJoinRows_right Y H i j

@[simp] theorem exchangeJoinColumnsEquiv_apply (X : Matrix (Fin r) (Fin c) F)
    (B : Matrix (Fin r) (Fin t) F) : exchangeJoinColumnsEquiv (X, B) = exchangeJoinColumns X B := by
  apply (exchangeJoinColumnsEquiv (F := F) (c := c) (t := t) (r := r)).symm.injective
  rw [MeasurableEquiv.symm_apply_apply]
  symm
  apply Prod.ext
  · funext i j
    exact exchangeJoinColumns_left X B i j
  · funext i j
    exact exchangeJoinColumns_right X B i j

variable [AddGroup F] [TopologicalSpace F] (ν : AdditiveHaarMeasure F) [SigmaFinite ν.measure]

/-- Splitting or joining rows preserves the nested additive product measure. -/
theorem measurePreserving_exchangeJoinRowsEquiv :
    MeasurePreserving (exchangeJoinRowsEquiv (F := F) (c := c) (t := t) (r := r))
      ((rectangularMeasure ν c r).prod (rectangularMeasure ν t r)) (rectangularMeasure ν (c + t) r) :=
  (measurePreserving_piCongrLeft (fun _ : Fin (c + t) => Measure.pi fun _ : Fin r => ν.measure)
    finSumFinEquiv).comp
    (measurePreserving_sumPiEquivProdPi (fun _ : Fin c ⊕ Fin t => Measure.pi fun _ : Fin r =>
      ν.measure)).symm

/-- Splitting or joining columns preserves the nested additive product measure. -/
theorem measurePreserving_exchangeJoinColumnsEquiv :
    MeasurePreserving (exchangeJoinColumnsEquiv (F := F) (c := c) (t := t) (r := r))
      ((rectangularMeasure ν r c).prod (rectangularMeasure ν r t)) (rectangularMeasure ν r (c + t)) := by
  have hrow := (measurePreserving_piCongrLeft (fun _ : Fin (c + t) => ν.measure) finSumFinEquiv).comp
    (measurePreserving_sumPiEquivProdPi (fun _ : Fin c ⊕ Fin t => ν.measure)).symm
  have hpi := measurePreserving_pi
    (fun _ : Fin r => (Measure.pi fun _ : Fin c => ν.measure).prod (Measure.pi fun _ : Fin t => ν.measure))
    (fun _ : Fin r => Measure.pi fun _ => ν.measure) (fun _ => hrow)
  have harr := measurePreserving_arrowProdEquivProdArrow (Fin c → F) (Fin t → F) (Fin r)
    (fun _ => Measure.pi fun _ : Fin c => ν.measure) (fun _ => Measure.pi fun _ : Fin t => ν.measure)
  exact hpi.comp harr.symm

end Splits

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

private def rectangularExchangeShear (g : G) (X : XMat) : YMat × Mat ≃ᵐ YMat × Mat where
  toFun x := (x.1, x.2 + ((g⁻¹).val + X * x.1 * (g⁻¹).val))
  invFun x := (x.1, x.2 - ((g⁻¹).val + X * x.1 * (g⁻¹).val))
  left_inv x := by simp
  right_inv x := by simp
  measurable_toFun := measurable_fst.prodMk
    (continuous_snd.add (continuous_const.add ((continuous_const.matrix_mul continuous_fst).matrix_mul
      continuous_const))).measurable
  measurable_invFun := measurable_fst.prodMk
    (continuous_snd.sub (continuous_const.add ((continuous_const.matrix_mul continuous_fst).matrix_mul
      continuous_const))).measurable

private theorem measurePreserving_rectangularExchangeShear (ν : AdditiveHaarMeasure F.Carrier)
    (g : G) (X : XMat) :
    MeasurePreserving (rectangularExchangeShear F m d g X)
      ((rectangularMeasure ν c r).prod (rectangularMeasure ν r r))
      ((rectangularMeasure ν c r).prod (rectangularMeasure ν r r)) := by
  have h : Measurable (Function.uncurry fun (Y : YMat) (B : Mat) => B + ((g⁻¹).val + X * Y * (g⁻¹).val)) :=
    (rectangularExchangeShear F m d g X).measurable.snd
  exact (MeasurePreserving.id _).skew_product h
    (Filter.Eventually.of_forall fun Y => (measurePreserving_add_right _ ((g⁻¹).val + X * Y * (g⁻¹).val)).map_eq)

private def rowNegation : GeneralLinear c F.Carrier := GeneralLinear.scalar (-1 : F.Carrierˣ)

private theorem rowNegation_val : (rowNegation F d).val = (-1 : Matrix (Fin c) (Fin c) F.Carrier) := by
  change Matrix.diagonal (fun _ => (-1 : F.Carrier)) = _
  ext i j
  by_cases hij : i = j <;> simp [hij]

private theorem rowNegation_determinantNorm : (T).determinantNorm c (rowNegation F d) = 1 := by
  have hunit : (T).normalizedAbsUnits (-1) = 1 := by
    apply Units.ext
    apply NNReal.eq
    change (T).shahidiAbsoluteValue ((-1 : F.Carrierˣ) : F.Carrier) = 1
    simp
  rw [rowNegation, (T).determinantNorm_scalar, hunit, one_pow]

private def rectangularExchangeRowChange (g : G) : YMat ≃ᵐ YMat :=
  (matrixMulRightEquiv g⁻¹).trans (matrixMulLeftEquiv (rowNegation F d))

private theorem rectangularExchangeRowChange_apply (g : G) (Y : YMat) :
    rectangularExchangeRowChange F m d g Y = -(Y * (g⁻¹).val) := by
  change (rowNegation F d).val * (Y * (g⁻¹).val) = _
  simp [rowNegation_val]

private theorem map_rectangularExchangeRowChange (ν : AdditiveHaarMeasure F.Carrier) (g : G) :
    (rectangularMeasure ν c r).map (rectangularExchangeRowChange F m d g) =
      ((T).determinantNorm r g : ℝ≥0) ^ c • rectangularMeasure ν c r := by
  change (rectangularMeasure ν c r).map (fun Y => (rowNegation F d).val * (Y * (g⁻¹).val)) = _
  simp_rw [← Matrix.mul_assoc]
  rw [padicRectangularHaarScaling F T c r (rectangularMeasure ν c r) (rowNegation F d) g,
    rowNegation_determinantNorm, Units.val_one, one_pow, one_div, inv_inv]

private theorem map_exchangeWeylInv (ν : AdditiveHaarMeasure F.Carrier) :
    (rectangularMeasure ν bRank r).map (matrixMulLeftEquiv (t := r) w₀⁻¹) =
      rectangularMeasure ν bRank r := by
  have h : (T).determinantNorm bRank w₀ = 1 :=
    NormalizedIntertwining.determinantNorm_eq_one_of_mem_integralSubgroup («T» := T) _
      ((GeneralLinearGroup.mem_integralSubgroup _ _ _).mpr
        ((Conductor.mem_integralSubgroup _ _ _).mp (OpenCell.blockWeyl_mem_integralSubgroup F d m)))
  have he := padicRectangularHaarScaling F T bRank r (rectangularMeasure ν bRank r) w₀⁻¹ 1
  change Measure.map (fun Z : Front => (w₀⁻¹).val * Z) _ = _
  simpa only [inv_one, Units.val_one, Matrix.mul_one, map_inv, h, map_one, Units.val_one,
    one_pow, div_one, inv_one, one_smul] using he

/-- The Haar change of variables on the two rectangular coordinates at a
fixed pivot and a fixed target column. -/
def rectangularExchangeAffineEquiv (g : G) (X : XMat) : YMat × Mat ≃ᵐ Front :=
  (((rectangularExchangeShear F m d g X).trans
    ((rectangularExchangeRowChange F m d g).prodCongr (MeasurableEquiv.refl Mat))).trans
    exchangeJoinRowsEquiv).trans (matrixMulLeftEquiv w₀⁻¹)

@[simp] theorem rectangularExchangeAffineEquiv_apply (g : G) (X : XMat) (Y : YMat) (B : Mat) :
    rectangularExchangeAffineEquiv F m d g X (Y, B) =
      (w₀⁻¹).val * rectangularExchangeLower Y g X B := by
  change (w₀⁻¹).val * exchangeJoinRowsEquiv
    (rectangularExchangeRowChange F m d g Y, B + ((g⁻¹).val + X * Y * (g⁻¹).val)) = _
  simp only [exchangeJoinRowsEquiv_apply, rectangularExchangeRowChange_apply, rectangularExchangeLower, add_assoc]

/-- The affine substitution pushes the product of the two supplied
rectangular Haar measures to the supplied rectangular Haar measure times
`|det g|^c`. -/
theorem map_rectangularExchangeAffineEquiv (ν : AdditiveHaarMeasure F.Carrier) (g : G) (X : XMat) :
    ((rectangularMeasure ν c r).prod (rectangularMeasure ν r r)).map
      (rectangularExchangeAffineEquiv F m d g X) =
        ((T).determinantNorm r g : ℝ≥0) ^ c • rectangularMeasure ν bRank r := by
  let eS := rectangularExchangeShear F m d g X
  let e₁ := rectangularExchangeRowChange F m d g
  let eR : YMat × Mat ≃ᵐ Front := exchangeJoinRowsEquiv
  let eW : Front ≃ᵐ Front := matrixMulLeftEquiv w₀⁻¹
  have hS := (measurePreserving_rectangularExchangeShear F m d ν g X).map_eq
  have hR := (measurePreserving_exchangeJoinRowsEquiv («r» := r) («c» := c) (t := r) ν).map_eq
  have hW := map_exchangeWeylInv F m d ν
  change ((rectangularMeasure ν c r).prod (rectangularMeasure ν r r)).map
    (eW ∘ (eR ∘ (Prod.map e₁ id ∘ eS))) = _
  rw [← Measure.map_map eW.measurable (eR.measurable.comp ((e₁.measurable.prodMap measurable_id).comp
    eS.measurable)), ← Measure.map_map eR.measurable ((e₁.measurable.prodMap measurable_id).comp
      eS.measurable), ← Measure.map_map (e₁.measurable.prodMap measurable_id) eS.measurable]
  rw [show Measure.map eS _ = _ from hS,
    ← Measure.map_prod_map _ _ e₁.measurable measurable_id,
    show Measure.map e₁ _ = _ from map_rectangularExchangeRowChange F m d ν g, Measure.map_id]
  rw [ENNReal.smul_def, Measure.prod_smul_left, Measure.map_smul _ eR.measurable.aemeasurable,
    show Measure.map eR _ = _ from hR, Measure.map_smul _ eW.measurable.aemeasurable,
    show Measure.map eW _ = _ from hW]
  simp only [ENNReal.smul_def]

/-- The affine substitution in scalar integral form. -/
theorem integral_rectangularExchangeAffineEquiv (ν : AdditiveHaarMeasure F.Carrier)
    (g : G) (X : XMat) (k : Front → ℂ) :
    (∫ x, k (rectangularExchangeAffineEquiv F m d g X x)
      ∂((rectangularMeasure ν c r).prod (rectangularMeasure ν r r))) =
        ((((T).determinantNorm r g : ℝ≥0) ^ c : ℝ) : ℂ) * ∫ z, k z ∂rectangularMeasure ν bRank r := by
  rw [← integral_map_equiv, map_rectangularExchangeAffineEquiv, integral_smul_nnreal_measure,
    NNReal.smul_def, Complex.real_smul, NNReal.coe_pow]

end Langlands.Shahidi

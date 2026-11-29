import Langlands.AllField.Group.GL.BlockModulusHaarProof
import Langlands.BaseChange.TwistedUpperRadicalLinear
import Langlands.HarmonicAnalysis.FiniteDimensionalQuotient

/-! # The Haar change of variables on the upper radical -/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear MeasureTheory MeasureTheory.Measure TraceFormula TwistedLocalDescent TwistedVanDijk
open scoped NNReal

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [IsModuleTopology F E] {n : ℕ} (σ : E ≃ₐ[F] E) (B : BlockShape n)

attribute [local instance] LocalFieldTopology.t2Space matrix_isModuleTopology

local notation "Lt" => Submodule.restrictScalars F (lowerLie (E := E) B)
local notation "U" => B.unipotentSubgroup E
local notation "absF" => residueAbsoluteNNReal F
local notation "δ" => LocalFieldData.leviModulus (LocalFieldData.ofInstances E) B

/-- The reciprocal of the upper determinant's absolute value is the discriminant
weight times the half-modulus. -/
theorem inv_absolute_det_twistedUpperRadicalOperator [FiniteDimensional F E]
    {l : ℕ} (hE : IsCyclicAlgebra σ l) (d : B.Levi E)
    (hD : twistedRelativeParabolicDiscriminant B σ d ≠ 0) :
    (absF (twistedUpperRadicalOperator B σ d).det)⁻¹ =
      (NNReal.sqrt (absF (twistedRelativeParabolicDiscriminant B σ d)))⁻¹ *
        NNReal.sqrt (δ d : ℝ≥0) := by
  let a := LinearMap.det ((twistedOperator B σ d).restrict (twistedOperator_le_lowerLie B σ d))
  let b := (twistedUpperRadicalOperator B σ d).det
  let D := twistedRelativeParabolicDiscriminant B σ d
  have hprod : D = a * b := twistedRelativeParabolicDiscriminant_eq_det_lower_mul_det_upper B σ d
  change D ≠ 0 at hD
  have ha : a ≠ 0 := (mul_ne_zero_iff.mp (hprod ▸ hD)).1
  have hsq : absF a ^ 2 = absF D * (δ d : ℝ≥0) := by
    apply NNReal.coe_injective
    simp only [NNReal.coe_pow, NNReal.coe_mul]
    exact residueNormalizedAbsoluteValue_det_twistedOperator_sq B σ hE d
  have habs : absF a = NNReal.sqrt (absF D) * NNReal.sqrt (δ d : ℝ≥0) := by
    rw [← NNReal.sqrt_mul, ← hsq, NNReal.sqrt_sq]
  have hs : NNReal.sqrt (absF D) ≠ 0 :=
    fun h => (map_ne_zero absF).mpr hD (NNReal.sqrt_eq_zero.mp h)
  calc
    (absF b)⁻¹ = absF a / absF D := by
      rw [hprod, map_mul, div_mul_eq_div_div, div_self ((map_ne_zero absF).mpr ha), one_div]
    _ = (NNReal.sqrt (absF D) * NNReal.sqrt (δ d : ℝ≥0)) /
        (NNReal.sqrt (absF D) * NNReal.sqrt (absF D)) := by
      rw [habs, NNReal.mul_self_sqrt]
    _ = (NNReal.sqrt (absF D))⁻¹ * NNReal.sqrt (δ d : ℝ≥0) := by
      rw [mul_div_mul_left _ _ hs, div_eq_mul_inv, mul_comm]

set_option maxHeartbeats 600000 in
/-- The upper-radical fibre at a Levi point with nonzero relative discriminant
pushes Haar measure forward with the determinant factor. -/
theorem map_twistedRadicalFibre [FiniteDimensional F E]
    [MeasurableSpace U] [BorelSpace U] (μ : Measure U) [μ.IsHaarMeasure]
    (hB : B.length ≤ 2) (d : B.Levi E) (hD : twistedRelativeParabolicDiscriminant B σ d ≠ 0) :
    μ.map (twistedRadicalFibre σ B d) =
      (absF (twistedUpperRadicalOperator B σ d).det)⁻¹ • μ := by
  let _ : MeasurableSpace F := borel F
  let _ : BorelSpace F := ⟨rfl⟩
  let _ : MeasurableSpace Lt := borel Lt
  let _ : BorelSpace Lt := ⟨rfl⟩
  let _ : MeasurableSpace (Multiplicative Lt) := borel _
  let _ : BorelSpace (Multiplicative Lt) := ⟨rfl⟩
  let _ : ContinuousSMul F Lt := IsModuleTopology.toContinuousSMul F Lt
  let _ : IsTopologicalAddGroup Lt := IsModuleTopology.isTopologicalAddGroup F Lt
  let e : U ≃ₜ* Multiplicative Lt := twoBlockRadicalCoordinates B hB
  let toCoord : U → Lt := fun y => (e y).toAdd
  let fromCoord : Lt → U := fun X => e.symm (Multiplicative.ofAdd X)
  let ν : Measure Lt := μ.map toCoord
  let _ : IsHaarMeasure (show Measure (Multiplicative Lt) from ν) := e.isHaarMeasure_map μ
  let _ : ν.IsAddHaarMeasure :=
    { toIsFiniteMeasureOnCompacts := (inferInstance :
        IsFiniteMeasureOnCompacts (show Measure (Multiplicative Lt) from ν))
      toIsOpenPosMeasure := (inferInstance :
        IsOpenPosMeasure (show Measure (Multiplicative Lt) from ν))
      map_add_left_eq_self x := map_mul_left_eq_self
        (show Measure (Multiplicative Lt) from ν) (Multiplicative.ofAdd x) }
  have hb : (twistedUpperRadicalOperator B σ d).det ≠ 0 := by
    rw [twistedRelativeParabolicDiscriminant_eq_det_lower_mul_det_upper] at hD
    exact (mul_ne_zero_iff.mp hD).2
  let Q := LinearMap.equivOfIsUnitDet (isUnit_iff_ne_zero.mpr hb)
  let T : Lt ≃L[F] Lt :=
    { toLinearEquiv := Q
      continuous_toFun := IsModuleTopology.continuous_of_linearMap Q.toLinearMap
      continuous_invFun := IsModuleTopology.continuous_of_linearMap Q.symm.toLinearMap }
  have hT : T.toLinearEquiv.toLinearMap = twistedUpperRadicalOperator B σ d :=
    LinearMap.coe_equivOfIsUnitDet (isUnit_iff_ne_zero.mpr hb)
  have hscale := map_linearEquiv_residueAbsolute F ν T
  rw [hT] at hscale
  have he : Measurable toCoord := e.continuous.measurable
  have he' : Measurable fromCoord := e.symm.continuous.measurable
  have hf : Measurable (twistedRadicalFibre σ B d) :=
    (continuous_twistedRadicalFibre σ B d).measurable
  have hid : fromCoord ∘ toCoord = id := funext e.symm_apply_apply
  have hν : ν.map fromCoord = μ := by
    change (μ.map toCoord).map fromCoord = μ
    rw [Measure.map_map he' he, hid, Measure.map_id]
  have hcomm : (T : Lt → Lt) ∘ toCoord = toCoord ∘ twistedRadicalFibre σ B d := by
    funext y
    change T.toLinearEquiv.toLinearMap (toCoord y) = toCoord (twistedRadicalFibre σ B d y)
    rw [hT]
    exact (twoBlockRadicalCoordinates_twistedRadicalFibre B σ hB d y).symm
  have hcommMap : ν.map T = (μ.map (twistedRadicalFibre σ B d)).map toCoord := by
    change (μ.map toCoord).map (T : Lt → Lt) = _
    rw [Measure.map_map T.continuous.measurable he, hcomm, ← Measure.map_map he hf]
  have h := congrArg (Measure.map fromCoord) (hcommMap.symm.trans hscale)
  rw [Measure.map_map he' he, hid, Measure.map_id, Measure.map_smul _ he'.aemeasurable, hν] at h
  exact h

private def orbitalRadicalConj (a : B.Levi E) (y : U) : U :=
  let e := B.unipotentAmbientEquivContinuous E
  e (B.leviAction E a (e.symm y))

omit [ValuativeRel E] [IsNonarchimedeanLocalField E] in
private theorem coe_orbitalRadicalConj (a : B.Levi E) (y : U) :
    (orbitalRadicalConj B a y : GeneralLinear n E) =
      B.leviEmbedding E a * (y : GeneralLinear n E) * (B.leviEmbedding E a)⁻¹ := by
  let e := B.unipotentAmbientEquivContinuous E
  change (B.unipotentAmbientEquiv E (B.leviAction E a (e.symm y)) : GeneralLinear n E) = _
  rw [BlockShape.unipotentAmbientEquiv_leviAction]
  exact congrArg (fun z : U =>
    B.leviEmbedding E a * (z : GeneralLinear n E) * (B.leviEmbedding E a)⁻¹)
    (e.apply_symm_apply y)

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
private theorem twistedRadicalFibre_twistedConj (a d : B.Levi E) :
    twistedRadicalFibre σ B (twistedConj (leviAut σ B) a d) =
      orbitalRadicalConj B (leviAut σ B a)⁻¹ ∘ twistedRadicalFibre σ B d ∘
        orbitalRadicalConj B a := by
  funext y
  apply Subtype.ext
  simp only [Function.comp_apply, coe_orbitalRadicalConj, coe_twistedRadicalFibre,
    twistedConj_apply, map_mul, map_inv, ← entrywiseAut_leviEmbedding]
  group

set_option maxHeartbeats 600000 in
private theorem continuous_orbitalRadicalConj (a : B.Levi E) :
    Continuous (orbitalRadicalConj B a) := by
  let e := B.unipotentAmbientEquivContinuous E
  have hpair : Continuous (fun u : B.unipotentRadical E => (a, u)) :=
    continuous_const.prodMk continuous_id
  exact e.continuous.comp (((B.continuous_leviAction E).comp hpair).comp e.symm.continuous)

variable [MeasurableSpace (GeneralLinear n E)] [BorelSpace (GeneralLinear n E)]

private theorem map_orbitalRadicalConj (a : B.Levi E) :
    (orbitalDescentRadicalHaar (E := E) B).map (orbitalRadicalConj B a) =
      ((δ a : ℝ≥0)⁻¹) • orbitalDescentRadicalHaar (E := E) B := by
  let e := (B.unipotentAmbientEquivContinuous E).toHomeomorph
  have ha : Measurable (B.leviAction E a) :=
    ((B.continuous_leviAction E).comp (continuous_const.prodMk continuous_id)).measurable
  have hcomp : orbitalRadicalConj B a ∘ e = e ∘ B.leviAction E a := by
    funext u
    exact congrArg (fun z : B.unipotentRadical E => e (B.leviAction E a z))
      ((B.unipotentAmbientEquivContinuous E).symm_apply_apply u)
  have hc : Measurable (orbitalRadicalConj B a) := (continuous_orbitalRadicalConj B a).measurable
  have hscale : (standardRadicalHaar E B).map (B.leviAction E a) =
      ((δ a : ℝ≥0)⁻¹) • standardRadicalHaar E B :=
    @Langlands.AllField.glBlockModulusHaar E _ (LocalFieldData.ofInstances E) n B
      inferInstance (inferInstance : BorelSpace (B.unipotentRadical E))
      (standardRadicalHaar E B) (isHaarMeasure_standardRadicalHaar E B) a
  change ((standardRadicalHaar E B).map e).map (orbitalRadicalConj B a) = _
  rw [Measure.map_map hc e.continuous.measurable, hcomp, ← Measure.map_map e.continuous.measurable ha,
    hscale,
    Measure.map_smul _ e.continuous.measurable.aemeasurable]
  rfl

set_option maxHeartbeats 600000 in
/-- The radical Jacobian over a Levi twisted orbit has a common discriminant factor. -/
theorem map_twistedRadicalFibre_of_twistedConj [FiniteDimensional F E]
    {l : ℕ} (hE : IsCyclicAlgebra σ l) (hB : B.length ≤ 2) (a d : B.Levi E)
    (hD : twistedRelativeParabolicDiscriminant B σ d ≠ 0) :
    let x := twistedConj (leviAut σ B) a d
    (orbitalDescentRadicalHaar (E := E) B).map (twistedRadicalFibre σ B x) =
      ((NNReal.sqrt (absF (twistedRelativeParabolicDiscriminant B σ d)))⁻¹ *
        NNReal.sqrt (δ x : ℝ≥0)) • orbitalDescentRadicalHaar (E := E) B := by
  have hc (m : B.Levi E) : Measurable (orbitalRadicalConj B m) :=
    (continuous_orbitalRadicalConj B m).measurable
  have hf : Measurable (twistedRadicalFibre σ B d) :=
    (continuous_twistedRadicalFibre σ B d).measurable
  have hδ : δ (twistedConj (leviAut σ B) a d) = δ d := by
    rw [twistedConj_apply, map_mul, map_mul, map_inv, leviModulus_leviAut]
    rw [mul_comm (δ a)⁻¹ (δ d), mul_assoc, inv_mul_cancel, mul_one]
  have hcancel : (δ a : ℝ≥0)⁻¹ * (δ ((leviAut σ B a)⁻¹) : ℝ≥0)⁻¹ = 1 := by
    rw [map_inv, leviModulus_leviAut]
    simp
  dsimp only
  rw [hδ, twistedRadicalFibre_twistedConj,
    ← Measure.map_map (hc _) (hf.comp (hc _)), ← Measure.map_map hf (hc _),
    map_orbitalRadicalConj, Measure.map_smul _ hf.aemeasurable,
    map_twistedRadicalFibre σ B _ hB d hD,
    Measure.map_smul _ (hc _).aemeasurable, Measure.map_smul _ (hc _).aemeasurable,
    map_orbitalRadicalConj, smul_smul, smul_smul,
    mul_right_comm _ _ (δ ((leviAut σ B a)⁻¹) : ℝ≥0)⁻¹, hcancel, one_mul,
    inv_absolute_det_twistedUpperRadicalOperator σ B hE d hD]

end Langlands.BaseChange

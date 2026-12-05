import Langlands.AllField.HarmonicAnalysis.PadicScalarHaarScalingProof
import Langlands.BaseChange.ConcordanceRingEquiv
import Langlands.JacquetLanglands.LocalGroupChange

/-! # Normalized determinant twists under change of local field model -/

noncomputable section

open MeasureTheory

namespace Langlands.JacquetLanglands

universe u v w

variable {F : Type u} {E : Type v}
  [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]

private theorem fieldNormUnits_eq_normalizedAbsUnits (x : Fˣ) :
    Plancherel.fieldNormUnits F x = (LocalFieldData.ofInstances F).normalizedAbsUnits x := by
  apply Units.ext
  apply NNReal.eq
  rw [Plancherel.fieldNormUnits_val, LocalFieldData.normalizedAbsUnits_coe,
    LocalField.residueNormalizedAbsoluteValue_of_ne_zero F x.ne_zero]
  simp only [LocalFieldData.normalizedAbs, ite_eq_right x.ne_zero, LocalFieldData.ord, neg_neg]
  rfl

/-- A bicontinuous field isomorphism preserves the normalized absolute value of units.
The two scalar multiplication maps have the same action on additive Haar measure after
transport by the isomorphism. -/
theorem fieldNormUnits_map_ringEquiv (e : F ≃+* E) (he : Continuous e) (he' : Continuous e.symm)
    (x : Fˣ) :
    Plancherel.fieldNormUnits E (Units.map e.toMonoidHom x) = Plancherel.fieldNormUnits F x := by
  let : MeasurableSpace F := borel F
  have hBF : BorelSpace F := ⟨rfl⟩
  let : MeasurableSpace E := borel E
  have hBE : BorelSpace E := ⟨rfl⟩
  have : @BorelSpace F (LocalFieldData.ofInstances F).topology _ := hBF
  have : @BorelSpace E (LocalFieldData.ofInstances E).topology _ := hBE
  let μ : Measure F := Measure.addHaar
  let ν := μ.map e
  have hμ : μ.IsAddHaarMeasure := inferInstanceAs (Measure.addHaar (G := F)).IsAddHaarMeasure
  have hν : ν.IsAddHaarMeasure := e.toAddEquiv.isAddHaarMeasure_map μ he he'
  have : @Measure.IsAddHaarMeasure F _ (LocalFieldData.ofInstances F).topology _ μ := hμ
  have : @Measure.IsAddHaarMeasure E _ (LocalFieldData.ofInstances E).topology _ ν := hν
  let y := Units.map e.toMonoidHom x
  have hF := AllField.HarmonicAnalysis.padicScalarHaarScaling F (LocalFieldData.ofInstances F) μ x
  have hE := AllField.HarmonicAnalysis.padicScalarHaarScaling E (LocalFieldData.ofInstances E) ν y
  have hmap : ν.map (fun a => (y : E) * a) = (μ.map (fun a => (x : F) * a)).map e := by
    rw [Measure.map_map (continuous_const_mul _).measurable he.measurable,
      Measure.map_map he.measurable (continuous_const_mul _).measurable]
    congr 1
    funext a
    exact (map_mul e (x : F) a).symm
  rw [hE, hF, Measure.map_smul] at hmap
  on_goal 2 => exact he.measurable.aemeasurable
  obtain ⟨K, hK, hK₀⟩ := exists_compact_mem_nhds (0 : E)
  have hpos : ν K ≠ 0 := (Measure.measure_pos_of_mem_nhds (μ := ν) hK₀).ne'
  have hfin : ν K ≠ ⊤ := hK.measure_lt_top.ne
  have h := congrArg (fun m : Measure E => m K) hmap
  simp only [Measure.smul_apply, Measure.nnreal_smul_coe_apply] at h
  rw [fieldNormUnits_eq_normalizedAbsUnits, fieldNormUnits_eq_normalizedAbsUnits]
  exact Units.ext (inv_inj.1 (ENNReal.coe_inj.1 ((ENNReal.mul_left_inj hpos hfin).1 h)))

variable {n : ℕ}

theorem determinantNorm_generalLinearRingEquiv (e : F ≃+* E) (he : Continuous e)
    (he' : Continuous e.symm) (g : GeneralLinear n F) :
    determinantNorm E n (BaseChange.generalLinearRingEquiv e he he' g) = determinantNorm F n g := by
  change Plancherel.fieldNormUnits E (Matrix.GeneralLinearGroup.det
    (Matrix.GeneralLinearGroup.map e.toRingHom g)) = Plancherel.fieldNormUnits F
      (Matrix.GeneralLinearGroup.det g)
  rw [Matrix.GeneralLinearGroup.map_det]
  exact fieldNormUnits_map_ringEquiv e he he' (GeneralLinear.determinant g)

/-- Essential square integrability survives a change of local field model. -/
theorem IsEssentiallySquareIntegrable.comp_ringEquiv
    {V : Type w} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (GeneralLinear n E) V}
    (h : IsEssentiallySquareIntegrable ρ) (e : F ≃+* E) (he : Continuous e)
    (he' : Continuous e.symm) :
    IsEssentiallySquareIntegrable (ρ.comp (BaseChange.generalLinearRingEquiv e he he').toMonoidHom) := by
  obtain ⟨s, hs⟩ := h
  let a := BaseChange.generalLinearRingEquiv (n := n) e he he'
  refine ⟨s, ?_⟩
  have htwist : Langlands.realPowerTwist (determinantNorm F n) (-s) (ρ.comp a.toMonoidHom) =
      (Langlands.realPowerTwist (determinantNorm E n) (-s) ρ).comp a.toMonoidHom := by
    ext g x
    change Langlands.realPowerTwist (determinantNorm F n) (-s) (ρ.comp a.toMonoidHom) g x =
      Langlands.realPowerTwist (determinantNorm E n) (-s) ρ (a g) x
    have hn : determinantNorm E n (a g) = determinantNorm F n g :=
      determinantNorm_generalLinearRingEquiv e he he' g
    rw [realPowerTwist_apply, realPowerTwist_apply, hn]
    rfl
  change IsSquareIntegrable (Langlands.realPowerTwist (determinantNorm F n) (-s) (ρ.comp a.toMonoidHom))
  rw [htwist]
  exact hs.comp_equiv a

end Langlands.JacquetLanglands

import Langlands.Stabilization.Conventions.HeightMeasure

/-! # Change of Haar measures on the zero fibre -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Stabilization.Conventions

open Global Global.AdelicGroupPoints GroupScheme TraceFormula.TwistedDiscrete.NormalizedDiscrete

universe u

theorem heightMeasure : HeightMeasureStatement.{u} := by
  intro F _ _ G _ _ hG A _ _ _ _ _ B S μG _ νA _ a b
  have ha : 0 < a := Measure.haarScalarFactor_pos_of_isHaarMeasure _ _
  have hb : 0 < b := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  have hGμ : μG = a • Measure.haar := Measure.isMulLeftInvariant_eq_smul _ _
  have hAν : νA = b • volume := Measure.isAddLeftInvariant_eq_smul _ _
  let m := (a / b) • S.measure
  have hz : ∀ᵐ g ∂m, B.height g = 0 := Measure.ae_smul_measure S.zero _
  have hprod : m.prod νA = a • S.measure.prod volume := by
    unfold m
    rw [Measure.prod_smul_left, hAν, Measure.prod_smul_right, smul_smul, div_mul_cancel₀ _ hb.ne']
  let join := fun p : AdelicGroupPoints F G × A => p.1 * B.lift p.2
  let cut := fun g => (g * (B.lift (B.height g))⁻¹, B.height g)
  let times := fun p : AdelicGroupPoints F G × AdelicGroupPoints F G => p.1 * p.2
  have htimes : Measurable times := measurable_fst.mul measurable_snd
  have hl := B.continuous_lift.measurable
  have hheight : Continuous B.height := B.project.continuous.comp
    (continuous_const.add (continuous_characterLog F G))
  have hcut : Measurable cut :=
    (measurable_id.mul (hl.comp hheight.measurable).inv).prodMk hheight.measurable
  have hjoin : Measurable join := S.product.measurable
  have hmaps (σ : Measure (AdelicGroupPoints F G)) :
      (σ.prod (νA.map B.lift)).map times = (σ.prod νA).map join := by
    have h := Measure.map_prod_map σ νA measurable_id hl
    rw [Measure.map_id] at h
    rw [h, Measure.map_map htimes (measurable_id.prodMap hl)]
    rfl
  have hreassemble : (m.prod νA).map join = μG := by
    rw [hprod, Measure.map_smul, show (S.measure.prod volume).map join = _ from S.product.map_eq]
    · exact hGμ.symm
    · exact hjoin.aemeasurable
  have recover (σ : Measure (AdelicGroupPoints F G)) (hzero : ∀ᵐ g ∂σ, B.height g = 0)
      (hpush : (σ.prod νA).map join = μG) : μG.map cut = σ.prod νA := by
    rw [← hpush, Measure.map_map hcut hjoin]
    refine (Measure.map_congr (f := cut ∘ join) (g := id) ?_).trans Measure.map_id
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := νA)).ae hzero] with p hp
    dsimp only [Function.comp_apply, cut, join, id]
    rw [B.height_mul_lift, hp, zero_add, mul_inv_cancel_right]
  have hrec := recover m hz hreassemble
  refine ⟨ha, hb, ?_, hrec, ?_⟩
  · rw [hAν, Measure.map_smul]
    exact hl.aemeasurable
  intro σ _
  constructor
  · rintro ⟨hzero, hp⟩
    have heq : σ.prod νA = m.prod νA :=
      (recover σ hzero ((hmaps σ).symm.trans hp.map_eq)).symm.trans hrec
    ext E
    apply (ENNReal.mul_left_inj (Metric.measure_closedBall_pos νA (0 : A) zero_lt_one).ne'
      measure_closedBall_lt_top.ne).mp
    rw [← Measure.prod_prod, ← Measure.prod_prod, heq]
  · rintro rfl
    exact ⟨hz, htimes, (hmaps m).trans hreassemble⟩

end Langlands.Stabilization.Conventions

import Langlands.BaseChange.CompactJacquetLeviWeylHaar
import Langlands.BaseChange.CompactJacquetTorusMeasure

/-! # Compatible ambient Haar measures for a Levi slope chamber -/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear JacquetLanglands MeasureTheory QuotientIntegration TraceFormula _root_.Topology

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u

section Centralizers

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {B : BlockShape n}
  (T : CompactJacquetSlopeTorus F B) (a : B.Levi F)
  (ha : IsRegularSemisimple (B.leviEmbedding F a))
  (hT : glCentralizer (B.leviEmbedding F a) = T.val.val)

/-- In the ambient group, inclusion of the Levi centralizer identifies it with the torus. -/
def CompactJacquetSlopeTorus.leviCentralizerToTorus :
    twistedCentralizer (MonoidHom.id (B.Levi F)) a ≃ₜ* T.val.val :=
  (blockWeylLeviTorusEquiv B a ha).trans (T.val.leviTorusProductEquiv B a ha hT).symm

@[simp] theorem CompactJacquetSlopeTorus.leviCentralizerToTorus_apply_val
    (x : twistedCentralizer (MonoidHom.id (B.Levi F)) a) :
    (T.leviCentralizerToTorus a ha hT x).val = B.leviEmbedding F x.val := by
  rw [CompactJacquetSlopeTorus.leviCentralizerToTorus, ContinuousMulEquiv.trans_apply,
    T.val.leviTorusProductEquiv_symm_val]
  rfl

end Centralizers

/-- Pushing the Levi centralizer measure to the ambient torus gives compatible ambient Weyl
measures and the product measure on the regular block coordinates of the chamber. -/
def CompactJacquetAmbientWeylHaarStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) (B : BlockShape n)
    [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
    [∀ i : Fin B.length, MeasurableSpace (GeneralLinear (B.size i) F)]
    [∀ i : Fin B.length, BorelSpace (GeneralLinear (B.size i) F)]
    (T : CompactJacquetSlopeTorus F B) (a : B.Levi F)
    (ha : IsRegularSemisimple (B.leviEmbedding F a))
    (hT : glCentralizer (B.leviEmbedding F a) = T.val.val),
    let Ts := blockCentralizerTorus B a ha
    let C := twistedCentralizer (MonoidHom.id (B.Levi F)) a
    ∀ (σ : ∀ i, Measure (Ts i).val) [∀ i, SigmaFinite (σ i)]
      (μC : Measure C) [μC.IsHaarMeasure] [μC.IsMulRightInvariant],
      MeasurePreserving (blockWeylLeviTorusEquiv B a ha) μC (Measure.pi σ) →
      ∀ (μG : Measure (GeneralLinear n F)) [μG.IsHaarMeasure],
        let μT := μC.map (T.leviCentralizerToTorus a ha hT)
        let τ : Measure T.val.regularPoints := μT.comap Subtype.val
        ∃ (_ : μT.IsHaarMeasure) (_ : μT.IsMulRightInvariant)
          (νG : Measure (LeftQuotient T.val.val)),
          IsCompatible T.val.val μG μT νG ∧ SigmaFinite νG ∧ SigmaFinite τ ∧
          T.val.HasOrdinaryLocalPushforwards μG
            (T.val.weightedOrdinaryOrbitMeasure νG τ T.val.discriminantWeight) ∧
          MeasurePreserving (T.blockRegularTorusPoint a ha hT)
            (τ.restrict (T.val.compactJacquetSlopePoints B T.le_levi))
            ((Measure.pi fun i => (σ i).comap Subtype.val).restrict (blockWeylTorusChamber Ts))

set_option maxHeartbeats 1000000 in
theorem compactJacquetAmbientWeylHaar : CompactJacquetAmbientWeylHaarStatement.{u} := by
  intro F _ _ _ _ n B _ _ _ _ T a ha hT Ts C σ hσ μC hμC hrightC hC μG hhaarG μT τ
  let e := T.leviCentralizerToTorus a ha hT
  let eprod := T.val.leviTorusProductEquiv B a ha hT
  let _ := LocalFieldTopology.generalLinear_t2Space F n
  let _ := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  let _ := LocalFieldTopology.generalLinear_secondCountableTopology F n
  let _ (i : Fin B.length) : SecondCountableTopology (GeneralLinear (B.size i) F) :=
    LocalFieldTopology.generalLinear_secondCountableTopology F (B.size i)
  let _ (i : Fin B.length) : SecondCountableTopology (Ts i).val :=
    IsInducing.subtypeVal.secondCountableTopology
  let _ := T.val.isClosed_val.locallyCompactSpace
  let _ : SecondCountableTopology T.val.val := IsInducing.subtypeVal.secondCountableTopology
  let _ : μG.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  let _ : μG.IsMulRightInvariant := generalLinear_haar_rightInvariant F n μG
  let _ : μT.IsHaarMeasure := e.isHaarMeasure_map μC
  let _ : μT.IsMulRightInvariant := isMulRightInvariant_map e μC
  let _ : μT.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  obtain ⟨νG, hνG⟩ := compatibleMeasureExists T.val.val T.val.isClosed_val μG μT
  have hνfinite : SigmaFinite νG := by
    let _ := leftQuotient_locallyCompactSpace T.val.val
    let _ := (leftQuotient_isOpenQuotientMap T.val.val).secondCountableTopology
    let _ := hνG.regular
    infer_instance
  have hτfinite : SigmaFinite τ := by
    have hreg : MeasurableSet T.val.regularPoints :=
      ((regularSemisimpleOpenConull F n).1.preimage continuous_subtype_val).measurableSet
    refine SigmaFinite.of_map _ measurable_subtype_coe.aemeasurable ?_
    change SigmaFinite ((μT.comap Subtype.val).map (Subtype.val : T.val.regularPoints → T.val.val))
    rw [map_comap_subtype_coe hreg]
    infer_instance
  have hmap : μT.map eprod = Measure.pi σ := by
    change (μC.map e).map eprod = Measure.pi σ
    have hprodMeasurable : Measurable eprod := eprod.continuous.measurable
    have heMeasurable : Measurable e := e.continuous.measurable
    rw [Measure.map_map hprodMeasurable heMeasurable]
    have he : eprod ∘ e = blockWeylLeviTorusEquiv B a ha := by
      funext x
      exact eprod.apply_symm_apply _
    rw [he, hC.map_eq]
  exact ⟨inferInstance, inferInstance, νG, hνG, hνfinite, hτfinite,
    ordinaryWeylHaarLocalPushforwards F n μG T.val μT νG hνG,
    compactJacquetTorusMeasure F n B T a ha hT μT σ hmap⟩

end Langlands.BaseChange

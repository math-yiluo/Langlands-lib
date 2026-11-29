import Langlands.BaseChange.EllipticWeylIntegration
import Langlands.JacquetLanglands.DivisionWeylWindow
import Langlands.JacquetLanglands.MatchedWeylTori

/-! # Transport of normalized Weyl measures for a pair of matching tori -/

noncomputable section

namespace Langlands.JacquetLanglands.MatchedWeylTori

open MeasureTheory Measure Set Langlands.BaseChange
open scoped ENNReal NNReal

universe u v

variable {F D : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] [DivisionRing D] [Algebra F D]
  [FiniteDimensional F D] [Algebra.IsCentral F D] [TopologicalSpace D] [IsModuleTopology F D]
  {n : ℕ} [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
  [MeasurableSpace Dˣ] [BorelSpace Dˣ]

/-- Pushforward of a split torus measure under the matched torus isomorphism. -/
def divisionTorusMeasure (P : MatchedWeylTori F D n) (μT : Measure P.splitTorus.val) :
    Measure P.divisionTorus.val := μT.map P.centralizerEquiv

/-- The transported measure of a split torus Haar measure is Haar. -/
theorem divisionTorusMeasure_isHaarMeasure (P : MatchedWeylTori F D n)
    (μT : Measure P.splitTorus.val) [μT.IsHaarMeasure] : (P.divisionTorusMeasure μT).IsHaarMeasure := by
  let : IsTopologicalRing D := isTopologicalRing F D
  exact P.centralizerEquiv.isHaarMeasure_map μT

/-- With transported torus measures, the two torus window volumes agree. -/
theorem windowVolume_eq (P : MatchedWeylTori F D n) (μT : Measure P.splitTorus.val) :
    P.divisionTorus.windowVolume (P.divisionTorusMeasure μT) =
      subgroupWindowVolume P.splitTorus.val μT := by
  have hW := (isClopen_divisionDeterminantWindow F D).2.measurableSet.preimage
    (continuous_subtype_val : Continuous (Subtype.val : P.divisionTorus.val → Dˣ)).measurable
  have he : Measurable (P.centralizerEquiv : P.splitTorus.val → P.divisionTorus.val) :=
    P.centralizerEquiv.continuous.measurable
  rw [DivisionWeylTorus.windowVolume, divisionTorusMeasure,
    Measure.map_apply he hW, subgroupWindowVolume]
  congr 1
  ext t
  exact P.mem_divisionDeterminantWindow_iff t

variable [MeasurableSpace (GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F))]
  [BorelSpace (GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F))]
  [MeasurableSpace (Dˣ ⧸ Subgroup.center Dˣ)] [BorelSpace (Dˣ ⧸ Subgroup.center Dˣ)]

/-- Functions with equal values at matched regular torus points have equal pushforward measures
    for the two normalized torus contributions. -/
theorem map_centralOrbitMeasure_eq (P : MatchedWeylTori F D n)
    (μT : Measure P.splitTorus.val) {X : Type v} [MeasurableSpace X]
    {f : (GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F)) → X}
    {f' : (Dˣ ⧸ Subgroup.center Dˣ) → X}
    (hf : Measurable f) (hf' : Measurable f')
    (hval : ∀ t : P.splitTorus.regularPoints,
      f' (QuotientGroup.mk (P.regularHomeomorph t).val.val) = f (QuotientGroup.mk t.val.val)) :
    (P.divisionTorus.centralOrbitMeasure (P.divisionTorusMeasure μT)).map f' =
      (P.splitTorus.ellipticOrbitMeasure μT).map f := by
  let e := P.centralizerEquiv
  let r := P.regularHomeomorph
  let μT' := P.divisionTorusMeasure μT
  let v : P.splitTorus.regularPoints → P.splitTorus.val := Subtype.val
  let v' : P.divisionTorus.regularPoints → P.divisionTorus.val := Subtype.val
  let τ := μT.comap v
  let τ' := μT'.comap v'
  have hSm : MeasurableSet P.splitTorus.regularPoints :=
    ((regularSemisimpleOpenConull F n).1.preimage continuous_subtype_val).measurableSet
  have hTm := P.divisionTorus.isOpen_regularPoints.measurableSet
  have hv : MeasurableEmbedding v := MeasurableEmbedding.subtype_coe hSm
  have hv' : MeasurableEmbedding v' := MeasurableEmbedding.subtype_coe hTm
  have he : Measurable e := e.continuous.measurable
  have hr : Measurable r := r.continuous.measurable
  have hre : e ⁻¹' P.divisionTorus.regularPoints = P.splitTorus.regularPoints := by
    ext t
    change IsRegular F D (e t).val ↔ IsRegularSemisimple t.val
    unfold IsRegular IsRegularSemisimple
    rw [P.correspondence.centralizerEquiv_charpoly_eq t]
    rfl
  have hτ : τ.map r = τ' := by
    apply hv'.map_injective
    change ((μT.comap v).map r).map v' = (μT'.comap v').map v'
    rw [Measure.map_map hv'.measurable hr, show v' ∘ r = e ∘ v from rfl,
      ← Measure.map_map he hv.measurable, hv.map_comap, hv'.map_comap]
    change (μT.restrict (range v)).map e = (μT.map e).restrict (range v')
    rw [show range v = P.splitTorus.regularPoints from Subtype.range_coe,
      show range v' = P.divisionTorus.regularPoints from Subtype.range_coe,
      Measure.restrict_map he hTm, hre]
  have hW : r ⁻¹' P.divisionTorus.windowPoints = P.splitTorus.ellipticWindowPoints := by
    ext t
    change (e t.val).val ∈ divisionDeterminantWindow F D ↔
      IsRegularElliptic t.val.val ∧ t.val.val ∈ degreeWindow (determinantOrder F n) n 0
    rw [P.mem_divisionDeterminantWindow_iff]
    exact ⟨fun h => ⟨(P.corresponds_regularHomeomorph t).1, h⟩, And.right⟩
  have hWm' : MeasurableSet P.divisionTorus.windowPoints :=
    (isClopen_divisionDeterminantWindow F D).2.measurableSet.preimage
      (continuous_subtype_val.comp continuous_subtype_val).measurable
  have hrestrict : (τ.restrict P.splitTorus.ellipticWindowPoints).map r =
      τ'.restrict P.divisionTorus.windowPoints := by
    rw [← hτ, Measure.restrict_map hr hWm', hW]
  let w (t : P.splitTorus.regularPoints) := (P.splitTorus.discriminantWeight t : ℝ≥0∞)
  let w' (t : P.divisionTorus.regularPoints) := (P.divisionTorus.discriminantWeight t : ℝ≥0∞)
  have hw' : Measurable w' :=
    P.divisionTorus.isLocallyConstant_discriminantWeight.continuous.measurable.coe_nnreal_ennreal
  have hw (t : P.splitTorus.regularPoints) : w' (r t) = w t :=
    congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (P.correspondence.centralizerWeight_eq t)
  let ρ := (τ.restrict P.splitTorus.ellipticWindowPoints).withDensity w
  let ρ' := (τ'.restrict P.divisionTorus.windowPoints).withDensity w'
  have hρ : ρ.map r = ρ' := by
    ext A hA
    change (Measure.map r ((τ.restrict P.splitTorus.ellipticWindowPoints).withDensity w)) A =
      ((τ'.restrict P.divisionTorus.windowPoints).withDensity w') A
    rw [Measure.map_apply hr hA, withDensity_apply _ (hr hA), withDensity_apply _ hA,
      ← lintegral_indicator (hr hA), ← lintegral_indicator hA, ← hrestrict,
      lintegral_map (hw'.indicator hA) hr]
    apply lintegral_congr
    intro t
    by_cases ht : r t ∈ A
    · rw [indicator_of_mem (show t ∈ r ⁻¹' A from ht), indicator_of_mem ht, hw]
    · rw [indicator_of_notMem (show t ∉ r ⁻¹' A from ht), indicator_of_notMem ht]
  let q (t : P.splitTorus.regularPoints) : GeneralLinear n F ⧸ Subgroup.center _ :=
    QuotientGroup.mk t.val.val
  let q' (t : P.divisionTorus.regularPoints) : Dˣ ⧸ Subgroup.center _ :=
    QuotientGroup.mk t.val.val
  have hq : Measurable q := QuotientGroup.continuous_mk.measurable.comp (measurable_subtype_coe.comp hv.measurable)
  have hq' : Measurable q' := QuotientGroup.continuous_mk.measurable.comp (measurable_subtype_coe.comp hv'.measurable)
  have hpush : (ρ'.map q').map f' = (ρ.map q).map f := by
    rw [Measure.map_map hf' hq', Measure.map_map hf hq, ← hρ,
      Measure.map_map (hf'.comp hq') hr]
    congr 1
    exact funext hval
  have hcard : Nat.card P.divisionTorus.RationalWeylGroup = Nat.card P.splitTorus.RationalWeylGroup :=
    P.correspondence.natCard_rationalWeylGroup_eq.symm
  let c := (Nat.card P.splitTorus.RationalWeylGroup : ℝ≥0∞)⁻¹ * (subgroupWindowVolume P.splitTorus.val μT)⁻¹
  calc
    _ = (c • ρ'.map q').map f' := by
      rw [DivisionWeylTorus.centralOrbitMeasure, hcard, P.windowVolume_eq]
    _ = (c • ρ.map q).map f := by rw [Measure.map_smul _ hf'.aemeasurable, Measure.map_smul _ hf.aemeasurable, hpush]
    _ = _ := rfl

end Langlands.JacquetLanglands.MatchedWeylTori

import Langlands.Analysis.Local.WeylChartTranslate
import Langlands.BaseChange.OrdinaryWeylHaarLocalPushforwards
import Langlands.JacquetLanglands.DivisionWeylDifferential
import Langlands.JacquetLanglands.DivisionWeylOrbit

/-! # Local Weyl pushforwards of Haar measure for division units -/

noncomputable section

namespace Langlands.JacquetLanglands

open MeasureTheory Measure Set Filter _root_.Topology
open Langlands.BaseChange Langlands.CentralSimple Langlands.QuotientIntegration
open scoped NNReal ENNReal

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u

variable {F D : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] [DivisionRing D] [Algebra F D]
  [FiniteDimensional F D] [Algebra.IsCentral F D] [TopologicalSpace D] [IsModuleTopology F D]

/-- The centralizer homeomorphism identifies the regular point subspaces. -/
def Corresponds.regularCentralizerHomeomorph {n : ℕ} {g : GeneralLinear n F} {g' : Dˣ}
    (h : Corresponds F D g g') :
    (WeylTorus.regularPoints ⟨glCentralizer g, g, h.1.1, rfl⟩) ≃ₜ
      (DivisionWeylTorus.regularPoints ⟨divisionCentralizer g', g', h.2.1, rfl⟩) :=
  h.centralizerEquiv.toHomeomorph.subtype fun t => by
    change IsRegularSemisimple t.val ↔ IsRegular F D (h.centralizerEquiv t).val
    unfold IsRegularSemisimple IsRegular
    rw [h.centralizerEquiv_charpoly_eq]

namespace DivisionWeylTorus

/-- The Weyl integration density on the regular points of the torus. -/
def discriminantWeight (T : DivisionWeylTorus F D) (t : T.regularPoints) : ℝ≥0 :=
  residueAbsoluteNNReal F (divisionWeylDiscriminant (F := F) t.val.val)

/-- Absolute discriminant weights match under the regular centralizer homeomorphism. -/
theorem _root_.Langlands.JacquetLanglands.Corresponds.centralizerWeight_eq
    {n : ℕ} {g : GeneralLinear n F} {g' : Dˣ} (h : Corresponds F D g g')
    (t : WeylTorus.regularPoints ⟨glCentralizer g, g, h.1.1, rfl⟩) :
    discriminantWeight ⟨divisionCentralizer g', g', h.2.1, rfl⟩
        (h.regularCentralizerHomeomorph t) =
      WeylTorus.discriminantWeight ⟨glCentralizer g, g, h.1.1, rfl⟩ t := by
  have he := ((h.on_centralizerEquiv t.val).mp t.property).weylDiscriminant_eq
  exact congrArg (residueAbsoluteNNReal F) he.symm

omit [TopologicalSpace D] [IsModuleTopology F D] in
/-- Regular torus points have positive absolute Weyl discriminant. -/
theorem discriminantWeight_pos (T : DivisionWeylTorus F D) (t : T.regularPoints) :
    0 < T.discriminantWeight t := by
  obtain ⟨hu, he⟩ := det_divisionWeylDifferential (F := F) t.val.val t.property
  exact (LocalField.residueNormalizedAbsoluteValue F).pos (he ▸ hu.ne_zero)

/-- The weight is locally constant on the regular torus. -/
theorem isLocallyConstant_discriminantWeight (T : DivisionWeylTorus F D) :
    IsLocallyConstant T.discriminantWeight := by
  obtain ⟨H, γ, hγ, rfl⟩ := T
  obtain ⟨g, h⟩ := exists_corresponds F D γ hγ
  let T : DivisionWeylTorus F D := ⟨divisionCentralizer γ, γ, hγ, rfl⟩
  change IsLocallyConstant T.discriminantWeight
  let S : WeylTorus F (reducedDegree F D) := ⟨glCentralizer g, g, h.1.1, rfl⟩
  let e := h.regularCentralizerHomeomorph
  have he : S.discriminantWeight ∘ e.symm = T.discriminantWeight := by
    funext t
    have ht := h.centralizerWeight_eq (e.symm t)
    change T.discriminantWeight (e (e.symm t)) = S.discriminantWeight (e.symm t) at ht
    rw [e.apply_symm_apply] at ht
    exact ht.symm
  rw [← he]
  exact (S.isLocallyConstant_discriminantWeight S.weylDiscriminant_ne_zero).comp_continuous
    e.symm.continuous

/-- The regular point set is open in the torus. -/
theorem isOpen_regularPoints (T : DivisionWeylTorus F D) : IsOpen T.regularPoints :=
  (isOpen_regularDivision F D).preimage continuous_subtype_val

omit [CharZero F] in
/-- A regular division centralizer is closed in the unit group. -/
theorem isClosed_subgroup (T : DivisionWeylTorus F D) : IsClosed (T.val : Set Dˣ) := by
  let : IsTopologicalGroup Dˣ := units_isTopologicalGroup F D
  let : T2Space Dˣ := units_t2Space F D
  obtain ⟨g, _, hg⟩ := T.property
  rw [← hg, divisionCentralizer_eq_centralizer]
  exact Set.isClosed_centralizer _

variable [MeasurableSpace Dˣ] [BorelSpace Dˣ]

/-- The product of the compatible coset measure and the regular torus measure, weighted by
    the absolute discriminant. -/
def weightedOrbitMeasure (T : DivisionWeylTorus F D)
    (ν : Measure (LeftQuotient T.val)) (μT : Measure T.val) :
    Measure (LeftQuotient T.val × T.regularPoints) :=
  (ν.prod (μT.comap Subtype.val)).withDensity (fun z => (T.discriminantWeight z.2 : ℝ≥0∞))

variable [IsTopologicalGroup Dˣ]

open Langlands.Analysis.WeylChart in
/-- Locally the Weyl map embeds its source into the unit group and takes the weighted
    measure on the branch to the ambient Haar measure there. -/
theorem exists_orbitMap_localPushforward (T : DivisionWeylTorus F D)
    (μ : Measure Dˣ) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (μT : Measure T.val) [μT.IsHaarMeasure] [μT.IsMulRightInvariant]
    (ν : Measure (LeftQuotient T.val)) (hν : IsCompatible T.val μ μT ν)
    (p : LeftQuotient T.val × T.regularPoints) :
    ∃ W : Set (LeftQuotient T.val × T.regularPoints), p ∈ W ∧ IsOpen W ∧
      IsOpenEmbedding (fun z : W => T.orbitMap z.val) ∧
      ((T.weightedOrbitMeasure ν μT).restrict W).map T.orbitMap = μ.restrict (T.orbitMap '' W) := by
  classical
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : CompleteSpace F := LocalGalois.localNormedField_complete F
  let : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
  let : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  let : MeasurableSpace F := borel F
  let : BorelSpace F := ⟨rfl⟩
  let : NormedRing D := finiteAlgebraNormedRing F D
  let : NormedAlgebra F D := finiteAlgebraNormedAlgebra F D
  let : ProperSpace D := FiniteDimensional.proper F D
  let : @CompleteSpace D PseudoMetricSpace.toUniformSpace := complete_of_proper
  let : IsUltrametricDist D := finiteAlgebraNormedRing_ultrametric F D
  let : MeasurableSpace D := borel D
  let : BorelSpace D := ⟨rfl⟩
  let : SecondCountableTopology Dˣ := Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
  let : LocallyCompactSpace T.val := T.isClosed_subgroup.locallyCompactSpace
  let : SecondCountableTopology T.val := IsInducing.subtypeVal.secondCountableTopology
  let : LocallyCompactSpace (LeftQuotient T.val) := leftQuotient_locallyCompactSpace T.val
  let : SecondCountableTopology (LeftQuotient T.val) :=
    (leftQuotient_isOpenQuotientMap T.val).secondCountableTopology
  let : SecondCountableTopology T.regularPoints := IsInducing.subtypeVal.secondCountableTopology
  obtain ⟨q₀, t₀⟩ := p
  let γ := t₀.val.val
  have hγreg : IsRegular F D γ := t₀.property
  have hdef : defect F γ = unitAdjointDefect F γ := rfl
  have hcompl : IsCompl (defect F γ).ker (defect F γ).range :=
    hdef ▸ isCompl_ker_range_unitAdjointDefect (F := F) γ
  have hγ : IsRegularPosition F γ := isRegularPosition_of_isCompl hcompl
  have hH : T.val = torusGroup γ :=
    (T.centralizer_eq t₀).symm.trans (divisionCentralizer_eq_centralizer γ)
  have hdet : (chartDifferential hγ).toLinearEquiv.toLinearMap.det =
      divisionWeylDiscriminant (F := F) γ := by
    rw [chartDifferential_eq hγ hcompl]
    exact (det_divisionWeylDifferential (F := F) γ hγreg).2
  have hscale : chartScale hγ = (T.discriminantWeight t₀)⁻¹ := by
    apply chartScale_eq_of_map
    have h := map_linearEquiv_residueAbsolute F (ringHaar hγ) (chartDifferential hγ)
    rw [hdet] at h
    exact h
  let w₀ := T.discriminantWeight t₀
  have hw : (w₀ : ℝ≥0∞) * (chartScale hγ : ℝ≥0∞) = 1 := by
    rw [hscale, ← ENNReal.coe_mul, mul_inv_cancel₀ (T.discriminantWeight_pos t₀).ne', ENNReal.coe_one]
  let U := T.discriminantWeight ⁻¹' {w₀}
  have hU : IsOpen U := T.isLocallyConstant_discriminantWeight.isOpen_fiber w₀
  obtain ⟨x₀, rfl⟩ : ∃ x₀, leftQuotientMap T.val x₀ = q₀ := Quotient.exists_rep q₀
  let N := (univ : Set (LeftQuotient T.val)) ×ˢ (Subtype.val '' U)
  have hN : N ∈ 𝓝 (leftQuotientMap T.val x₀, t₀.val) :=
    (isOpen_univ.prod (T.isOpen_regularPoints.isOpenMap_subtype_val _ hU)).mem_nhds
      ⟨trivial, t₀, rfl, rfl⟩
  obtain ⟨W, hWN, hWo, hW0, hWemb, hWmap⟩ :=
    exists_orbitMap_localPushforward_of_eq hγ hH T.val_mul_comm μ μT ν hν x₀ t₀.val rfl hN
  let ι : LeftQuotient T.val × T.regularPoints → LeftQuotient T.val × T.val :=
    Prod.map id Subtype.val
  have hι : IsOpenEmbedding ι := IsOpenEmbedding.id.prodMap
    T.isOpen_regularPoints.isOpenEmbedding_subtypeVal
  have hWsub : W ⊆ range ι := by
    intro z hz
    obtain ⟨-, t, -, ht⟩ := hWN hz
    exact ⟨(z.1, t), Prod.ext rfl ht⟩
  let c := Langlands.Analysis.WeylChart.orbitMap T.val_mul_comm
  have horbit : T.orbitMap = c ∘ ι := by
    funext p
    obtain ⟨q, t⟩ := p
    induction q using Quotient.inductionOn with
    | h x => rfl
  let V := ι ⁻¹' W
  have hVo : IsOpen V := hWo.preimage hι.continuous
  refine ⟨V, hW0, hVo, ?_, ?_⟩
  · have heq : (fun z : V => T.orbitMap z.val) = (fun z : W => c z.val) ∘ W.restrictPreimage ι := by
      funext z
      rw [horbit]
      rfl
    rw [heq]
    exact hWemb.comp (hι.restrictPreimage W)
  · have := hν.regular
    let ρ₀ := ν.prod (μT.comap (Subtype.val : T.regularPoints → T.val))
    have hweight : (T.weightedOrbitMeasure ν μT).restrict V = (w₀ : ℝ≥0∞) • ρ₀.restrict V := by
      rw [weightedOrbitMeasure, restrict_withDensity hVo.measurableSet, ← withDensity_const]
      apply withDensity_congr_ae
      filter_upwards [ae_restrict_mem hVo.measurableSet] with z hz
      obtain ⟨-, t, ht, he⟩ := hWN hz
      have hz₂ : z.2 = t := Subtype.ext he.symm
      rw [hz₂]
      exact congrArg _ (Set.mem_singleton_iff.mp ht)
    have hval : MeasurableEmbedding (Subtype.val : T.regularPoints → T.val) :=
      MeasurableEmbedding.subtype_coe T.isOpen_regularPoints.measurableSet
    have hcomap : (μT.comap Subtype.val).map (Subtype.val : T.regularPoints → T.val) =
        μT.restrict T.regularPoints := by rw [hval.map_comap, Subtype.range_coe]
    have : SigmaFinite (μT.comap (Subtype.val : T.regularPoints → T.val)) :=
      SigmaFinite.of_map _ hval.measurable.aemeasurable (by rw [hcomap]; infer_instance)
    have hρ₀ : ρ₀.map ι = (ν.prod μT).restrict (univ ×ˢ T.regularPoints) := by
      rw [← Measure.map_prod_map ν _ measurable_id hval.measurable, Measure.map_id, hcomap,
        ← Measure.prod_restrict, Measure.restrict_univ]
    have hmapι : (ρ₀.restrict V).map ι = (ν.prod μT).restrict W := by
      rw [← hι.measurableEmbedding.restrict_map, hρ₀, Measure.restrict_restrict hWo.measurableSet]
      congr 1
      apply inter_eq_left.mpr
      intro z hz
      obtain ⟨-, t, -, ht⟩ := hWN hz
      exact ⟨trivial, ht ▸ t.property⟩
    have hc : Measurable c := (continuous_orbitMap _).measurable
    have himage : T.orbitMap '' V = c '' W := by
      rw [horbit, image_comp, image_preimage_eq_of_subset hWsub]
    rw [hweight, himage, horbit, Measure.map_smul,
      ← Measure.map_map hc hι.continuous.measurable, hmapι, hWmap, smul_smul, hw, one_smul]
    exact (hc.comp hι.continuous.measurable).aemeasurable

end DivisionWeylTorus

end Langlands.JacquetLanglands

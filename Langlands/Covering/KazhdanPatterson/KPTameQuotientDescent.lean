import Langlands.Analysis.Local.CompactOpenOrbitMassProof
import Langlands.Analysis.Local.QuotientIntegralSupport
import Langlands.Analysis.Local.QuotientMeasureEquiv
import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.BaseChange.OrbitalIntegral
import Langlands.Group.OpenHomLeftQuotient

/-! # Normalized unit descent along a closed subgroup -/

noncomputable section

namespace Langlands.KazhdanPatterson

open MeasureTheory MeasureTheory.Measure QuotientIntegration
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

/-- Descent on the compact open orbit, in coordinates on the intermediate subgroup.
The two stabilizer measures agree after mapping to the ambient group. -/
def KPTameQuotientDescent : Prop :=
  ∀ {G D : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [T2Space D]
    [LocallyCompactSpace D] [SecondCountableTopology D] [MeasurableSpace D] [BorelSpace D]
    (Z M : Subgroup G) (U : Subgroup D) (e : D ≃ₜ* M) (hZM : Z ≤ M),
    IsClosed (Z : Set G) → IsClosed (M : Set G) → IsClosed (U : Set D) →
    (∀ d, (e d).val ∈ Z ↔ d ∈ U) →
    ∀ (J : OpenSubgroup G), IsCompact (J : Set G) →
    ∀ (μG : Measure G) [μG.IsHaarMeasure] [μG.IsMulRightInvariant]
      (μD : Measure D) [μD.IsHaarMeasure] [μD.IsMulRightInvariant],
    μG (J : Set G) = 1 → μD {d | (e d).val ∈ J} = 1 →
    ∀ (μU : Measure U) [μU.IsHaarMeasure] [μU.IsMulRightInvariant],
    ∃ (μZ : Measure Z) (_ : μZ.IsHaarMeasure) (_ : μZ.IsMulRightInvariant)
      (νG : Measure (LeftQuotient Z)) (νD : Measure (LeftQuotient U)),
      IsCompatible Z μG μZ νG ∧ IsCompatible U μD μU νD ∧
      Measure.map (fun u : U => (e u.val).val) μU = Measure.map (fun z : Z => z.val) μZ ∧
      ∀ (f : LeftQuotient Z → ℂ) (w : LeftQuotient U → ℂ), StronglyMeasurable f →
        Function.support f ⊆ leftQuotientProjection hZM ⁻¹' compactOpenQuotientOrbit M J →
        (∀ (k : J) q, f (rightTranslate Z (k : G) q) = f q) →
        (∀ d : D, f (leftQuotientMap Z (e d).val) = w (leftQuotientMap U d)) →
        (∫ q, f q ∂νG) = ∫ q, w q ∂νD

set_option maxHeartbeats 900000 in
theorem kpTameQuotientDescent : KPTameQuotientDescent := by
  intro G D _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Z M U e hZM hZ hM hU he J hJ
    μG _ _ μD _ _ hG hD μU _ _
  let L := Z.subgroupOf M
  let j : U ≃ₜ* L := subgroupContinuousMulEquiv e U L he
  let a := HaarModulus.VectorFiltration.subgroupOfContinuousMulEquiv hZM
  let q := leftQuotientHomeomorphOfOpenHom e.toMonoidHom U L
    (by ext d; exact (he d).symm) e.continuous e.toHomeomorph.isOpenMap (fun y => by
      refine ⟨e.symm y, ?_⟩
      change y * (e (e.symm y))⁻¹ ∈ L
      rw [e.apply_symm_apply, mul_inv_cancel]
      exact L.one_mem)
  let : LocallyCompactSpace M := hM.locallyCompactSpace
  let : LocallyCompactSpace Z := hZ.locallyCompactSpace
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  let : SecondCountableTopology M := _root_.Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : SecondCountableTopology Z := _root_.Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : SecondCountableTopology U := _root_.Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let μM := Measure.map e μD
  let μL := Measure.map j μU
  let μZ := Measure.map a μL
  let : μM.IsHaarMeasure := e.isHaarMeasure_map μD
  let : μM.IsMulRightInvariant := isMulRightInvariant_map e μD
  let : μL.IsHaarMeasure := j.isHaarMeasure_map μU
  let : μL.IsMulRightInvariant := isMulRightInvariant_map j μU
  let : μZ.IsHaarMeasure := a.isHaarMeasure_map μL
  let : μZ.IsMulRightInvariant := isMulRightInvariant_map a μL
  let : μG.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μG
  let : μD.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μD
  let : μM.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μM
  let : μZ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μZ
  let : μU.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μU
  obtain ⟨νD, hνD⟩ := compatibleMeasureExists U hU μD μU
  obtain ⟨νG, hνG⟩ := compatibleMeasureExists Z hZ μG μZ
  obtain ⟨νM, hνM⟩ := compatibleMeasureExists M hM μG μM
  have hνL : IsCompatible L μM μL (Measure.map q νD) :=
    isCompatible_map_equiv e U L j (fun _ => rfl) q (fun _ => rfl) μD μU νD hνD
  refine ⟨μZ, inferInstance, inferInstance, νG, νD, hνG, hνD, ?_, ?_⟩
  · have hv : Measurable (fun z : Z => z.val) := continuous_subtype_val.measurable
    have ha : Measurable (⇑a) := a.continuous.measurable
    have hj : Measurable (⇑j) := j.continuous.measurable
    unfold μZ μL
    rw [Measure.map_map hv ha,
      Measure.map_map (hv.comp ha) hj]
    rfl
  · intro f w hf hs hi hw
    let : LocallyCompactSpace (LeftQuotient M) := leftQuotient_locallyCompactSpace M
    let : SecondCountableTopology (LeftQuotient M) :=
      _root_.Topology.IsOpenQuotientMap.secondCountableTopology (leftQuotient_isOpenQuotientMap M)
    let : νM.Regular := hνM.regular
    have hm : μM {x : M | x.val ∈ J} = 1 := by
      unfold μM
      have he' : Measurable (⇑e) := e.continuous.measurable
      have hset : MeasurableSet {x : M | x.val ∈ J} :=
        (J.isOpen.preimage continuous_subtype_val).measurableSet
      rw [Measure.map_apply he' hset]
      exact hD
    obtain ⟨_, _, _, _, _, _, _, _, _, hmass, _⟩ := compactOpenOrbitMass M hM μG μM J hJ νM hνM
    have hvol : νM.real (compactOpenQuotientOrbit M J) = 1 := by
      rw [measureReal_def, show νM (compactOpenQuotientOrbit M J) = _ from hmass, hG, hm,
        div_one, ENNReal.toReal_one]
    have h := (quotientIntegralSupport hZM hZ hM (show Measure.map a μL = μZ from rfl)
      hνG hνM hνL J hJ f hf hs hi).2
    rw [h, hvol, one_smul]
    refine (integral_map_equiv q.toMeasurableEquiv (fun x => f (relativeLeftQuotientMap Z M 1 x))).trans ?_
    congr 1
    funext x
    induction x using Quotient.inductionOn with
    | h d =>
      change f (leftQuotientMap Z ((e d).val * 1)) = w (leftQuotientMap U d)
      rw [mul_one, hw]

end Langlands.KazhdanPatterson

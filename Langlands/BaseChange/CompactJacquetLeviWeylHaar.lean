import Langlands.BaseChange.CompactJacquetLeviWeylIntegral
import Langlands.BaseChange.ConcordantIntegralComparison
import Langlands.BaseChange.SatakeBlockConstantTerm
import Langlands.TraceFormula.PiQuotientMeasure

/-! # Compatible Haar measures for the Levi slope Weyl integral -/

noncomputable section

namespace Langlands.BaseChange

open Correspondence GeneralLinear JacquetLanglands MeasureTheory MeasureTheory.Measure
  QuotientIntegration RankinSelberg Set TraceFormula Unramified

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u

section Centralizers

variable {F : Type u} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
  {n : ℕ} (B : BlockShape n) (a : B.Levi F) (ha : IsRegularSemisimple (B.leviEmbedding F a))

local notation "Ts" => blockCentralizerTorus B a ha
local notation "C" => twistedCentralizer (MonoidHom.id (B.Levi F)) a

omit [TopologicalSpace F] [IsTopologicalRing F] in
private theorem mem_leviCentralizer_iff (x : B.Levi F) :
    x ∈ C ↔ ∀ i, x i ∈ (Ts i).val := by
  rw [mem_twistedCentralizer_pi]
  simp only [twistedCentralizer_id, blockCentralizerTorus]

/-- The torus in the Levi is the product of the tori in its blocks. -/
def blockWeylLeviTorusEquiv : C ≃ₜ* ∀ i, (Ts i).val :=
  piSubgroupEquiv (fun i => (Ts i).val) C (mem_leviCentralizer_iff B a ha)

/-- The left quotient by the Levi torus is the product of the left quotients in the blocks. -/
def blockWeylLeviQuotientEquiv : LeftQuotient C ≃ₜ ∀ i, LeftQuotient (Ts i).val :=
  piLeftQuotientHomeomorph (fun i => (Ts i).val) C (mem_leviCentralizer_iff B a ha)

theorem blockWeylLeviQuotientEquiv_mk (x : B.Levi F) :
    blockWeylLeviQuotientEquiv B a ha (Quotient.mk _ x) =
      fun i => (Quotient.mk _ (x i) : LeftQuotient (Ts i).val) :=
  rfl

end Centralizers

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

/-- The normalized group measures in the Levi slope integral admit compatible torus and quotient
measures that are products in the block coordinates. -/
def CompactJacquetLeviWeylHaarStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {k n : ℕ}
    (r : Fin k → ℕ) (hr : ∑ i, (r i + 1) = n + 1),
    let B := succBlockShape r hr
    ∀ (T : CompactJacquetSlopeTorus F.Carrier B) (a : B.Levi F.Carrier)
      (ha : IsRegularSemisimple (B.leviEmbedding F.Carrier a)),
      glCentralizer (B.leviEmbedding F.Carrier a) = T.val.val →
      let Ts := blockCentralizerTorus B a ha
      let C := twistedCentralizer (MonoidHom.id (B.Levi F.Carrier)) a
      ∀ (σ : ∀ i, Measure (Ts i).val) [∀ i, (σ i).IsHaarMeasure],
        letI : ∀ i, (σ i).IsMulRightInvariant := fun i =>
          WeylTorus.isMulRightInvariant_of_isHaarMeasure (Ts i) (σ i)
        ∃ (ν : ∀ i, Measure (LeftQuotient (Ts i).val)) (μC : Measure C)
          (_ : μC.IsHaarMeasure) (_ : μC.IsMulRightInvariant)
          (νM : Measure (LeftQuotient C)),
          (∀ i, IsCompatible (Ts i).val (sphericalHaar F (r i)) (σ i) (ν i)) ∧
          IsCompatible C (orbitalDescentLeviHaar F.Carrier B) μC νM ∧
          MeasurePreserving (blockWeylLeviTorusEquiv B a ha) μC (Measure.pi σ) ∧
          MeasurePreserving (blockWeylLeviQuotientEquiv B a ha) νM (Measure.pi ν) ∧
          ∀ f : B.Levi F.Carrier → ℂ,
            IntegrableOn f T.leviOrbitRange (orbitalDescentLeviHaar F.Carrier B) →
            let τ (i) := (σ i).comap (Subtype.val : (Ts i).regularPoints → (Ts i).val)
            let L := blockWeylTorusChamber Ts
            let J := blockWeylLeviOrbitIntegrand Ts T ν f
            (∀ᵐ t ∂(Measure.pi τ).restrict L,
              Integrable (fun q => f (blockWeylOrbit Ts q t)) (Measure.pi ν)) ∧
            IntegrableOn J L (Measure.pi τ) ∧
            (∫ t in L, ‖J t‖ ∂Measure.pi τ) ≤
              ∫ m in T.leviOrbitRange, ‖f m‖ ∂orbitalDescentLeviHaar F.Carrier B ∧
            (∫ m in T.leviOrbitRange, f m ∂orbitalDescentLeviHaar F.Carrier B) =
              ∫ t in L, J t ∂Measure.pi τ

set_option maxHeartbeats 1400000 in
theorem compactJacquetLeviWeylHaar : CompactJacquetLeviWeylHaarStatement.{u} := by
  intro p _ F k n r hr B T a ha hT Ts C σ hσ
  let μ (i) := sphericalHaar F (r i)
  let C' (i) := (Ts i).val
  have hC (x : B.Levi F.Carrier) : x ∈ C ↔ ∀ i, x i ∈ C' i :=
    mem_leviCentralizer_iff B a ha x
  have hclosed (i) : IsClosed (C' i : Set (GeneralLinear (B.size i) F.Carrier)) :=
    WeylTorus.isClosed_val (Ts i)
  let _ (i) : LocallyCompactSpace (C' i) := (hclosed i).locallyCompactSpace
  let _ (i) : SecondCountableTopology (C' i) := _root_.Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let _ (i) : (μ i).IsHaarMeasure := inferInstanceAs (sphericalHaar F (r i)).IsHaarMeasure
  let _ (i) : (μ i).Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  let _ (i) : (μ i).IsMulRightInvariant := generalLinear_haar_rightInvariant F.Carrier (B.size i) (μ i)
  let _ (i) : (σ i).Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  let _ (i) : (σ i).IsMulRightInvariant :=
    WeylTorus.isMulRightInvariant_of_isHaarMeasure (Ts i) (σ i)
  have hex (i) : CompatibleMeasureExists (C' i) (μ i) (σ i) :=
    compatibleMeasureExists (C' i) (hclosed i) (μ i) (σ i)
  choose ν hν using hex
  obtain ⟨μC, hμHaar, hμRight, hμShift, νM, hνM, heQ⟩ :=
    exists_compatible_piLeftQuotient C' C hC hclosed μ σ hσ (fun _ => inferInstance) ν hν
  have hμ : orbitalDescentLeviHaar F.Carrier B = Measure.pi μ :=
    orbitalDescentLeviHaar_eq_pi_sphericalHaar F hr
  have hφ : MeasurePreserving (blockWeylLeviTorusEquiv B a ha) μC (Measure.pi σ) := by
    let φ := blockWeylLeviTorusEquiv B a ha
    let j (x : ∀ i, C' i) : B.Levi F.Carrier := fun i => (x i).val
    have hj : MeasurableEmbedding j := (_root_.Topology.IsClosedEmbedding.piMap
      fun i => (hclosed i).isClosedEmbedding_subtypeVal).measurableEmbedding
    have hφ : Measurable φ := φ.continuous.measurable
    let _ (i) : SigmaFinite ((σ i).map (Subtype.val : C' i → GeneralLinear (B.size i) F.Carrier)) :=
      (hclosed i).isClosedEmbedding_subtypeVal.measurableEmbedding.sigmaFinite_map
    refine ⟨hφ, hj.map_injective ?_⟩
    rw [Measure.map_map hj.measurable hφ]
    change μC.map Subtype.val = (Measure.pi σ).map j
    exact hμShift.trans (Measure.pi_map_pi (fun i => measurable_subtype_coe.aemeasurable)).symm
  refine ⟨ν, μC, hμHaar, hμRight, νM, hν, hμ.symm ▸ hνM, hφ, heQ, ?_⟩
  intro f hf τ L J
  let _ (i) : SigmaFinite (μ i) := inferInstance
  let _ (i) : SigmaFinite (ν i) := by
    let _ := leftQuotient_locallyCompactSpace (C' i)
    let _ := _root_.Topology.IsOpenQuotientMap.secondCountableTopology
      (leftQuotient_isOpenQuotientMap (C' i))
    let _ := (hν i).regular
    infer_instance
  let _ (i) : SigmaFinite (τ i) := by
    have hreg : MeasurableSet (Ts i).regularPoints :=
      ((regularSemisimpleOpenConull F.Carrier (B.size i)).1.preimage continuous_subtype_val).measurableSet
    have hv : MeasurableEmbedding (Subtype.val : (Ts i).regularPoints → (Ts i).val) :=
      MeasurableEmbedding.subtype_coe hreg
    refine SigmaFinite.of_map _ hv.measurable.aemeasurable ?_
    change SigmaFinite (((σ i).comap Subtype.val).map (Subtype.val : (Ts i).regularPoints → (Ts i).val))
    rw [hv.map_comap, Subtype.range_coe]
    infer_instance
  have hlocal (i) : (Ts i).HasOrdinaryLocalPushforwards (μ i)
      ((Ts i).weightedOrdinaryOrbitMeasure (ν i) (τ i) (Ts i).discriminantWeight) :=
    ordinaryWeylHaarLocalPushforwards F.Carrier (B.size i) (μ i) (Ts i) (σ i) (ν i) (hν i)
  simpa only [hμ] using compactJacquetLeviWeylIntegral F.Carrier (n + 1) B T a ha hT
    μ ν τ hlocal f (hμ ▸ hf)

end Langlands.BaseChange

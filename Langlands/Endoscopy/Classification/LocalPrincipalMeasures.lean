import Langlands.Endoscopy.Classification.LocalPrincipalChart
import Langlands.Analysis.Local.CompactFactorizationHaar

noncomputable section
namespace Langlands.Endoscopy.Classification.PrincipalCuts
open MeasureTheory MeasureTheory.Measure
open scoped NNReal
universe g b

variable {G : LocalGroup.{g}} {M : LocalGroup.{b}} [SecondCountableTopology G.X]
  [SecondCountableTopology M.X]

private theorem productHaar (i : M.X →ₜ* G.X) (U Q : Subgroup G.X)
    (hn : ∀ m, i m ∈ Subgroup.normalizer (U : Set G.X))
    (F : M.X × U ≃ₜ Q) (hf : ∀ x, (F x).val = i x.1 * x.2.val)
    (du : Measure U) [du.IsHaarMeasure] [LocallyCompactSpace U] :
    ((M.haar.prod du).map F).IsHaarMeasure := by
  let : SecondCountableTopology U := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have hfin : IsFiniteMeasureOnCompacts ((M.haar.prod du).map F) :=
    IsFiniteMeasureOnCompacts.map _ F
  have hopen := F.continuous.isOpenPosMeasure_map (μ := M.haar.prod du) F.surjective
  have hleft : ((M.haar.prod du).map F).IsMulLeftInvariant := by
    refine ⟨fun g => ?_⟩
    obtain ⟨x, rfl⟩ := F.surjective g
    let c : M.X → U := fun m => HaarModulus.normalizerConj U
      (⟨i m, hn m⟩ : Subgroup.normalizer (U : Set G.X))⁻¹ x.2
    have hc : Continuous c := by
      exact ((i.continuous.inv.mul continuous_const).mul
        i.continuous.inv.inv).subtype_mk _
    have hT : MeasurePreserving (fun y : M.X × U => (x.1 * y.1, c y.1 * y.2))
        (M.haar.prod du) (M.haar.prod du) := by
      refine MeasurePreserving.skew_product (μa := M.haar) (μb := M.haar) (μc := du) (μd := du)
        (g := fun m u => c m * u) (measurePreserving_mul_left M.haar x.1) ?_ ?_
      · exact ((hc.comp continuous_fst).mul continuous_snd).measurable
      · exact Filter.Eventually.of_forall fun m => map_mul_left_eq_self du (c m)
    have he : (fun p => F x * p) ∘ F =
        F ∘ (fun y : M.X × U => (x.1 * y.1, c y.1 * y.2)) := by
      funext y
      apply Subtype.ext
      simp only [Function.comp_apply, Subgroup.coe_mul, hf, map_mul]
      change _ = i x.1 * i y.1 * ((i y.1)⁻¹ * x.2.val * ((i y.1)⁻¹)⁻¹ * y.2.val)
      simp only [inv_inv, mul_assoc, mul_inv_cancel_left]
    rw [Measure.map_map (measurable_const_mul _) F.continuous.measurable, he,
      ← Measure.map_map F.continuous.measurable hT.measurable, hT.map_eq]
  exact {}

/-- Absorb the scalar from compact factorization into the Haar measure of K. -/
theorem exists_iwasawa (i : M.X →ₜ* G.X) (U Q K : Subgroup G.X)
    (hu : IsClosed (U : Set G.X)) (hq : IsClosed (Q : Set G.X)) (hk : IsCompact (K : Set G.X))
    (hn : ∀ m, i m ∈ Subgroup.normalizer (U : Set G.X))
    (F : M.X × U ≃ₜ Q) (hf : ∀ x, (F x).val = i x.1 * x.2.val)
    (hQK : ∀ g : G.X, ∃ q ∈ Q, ∃ k ∈ K, g = q * k) :
    ∃ (du : Measure U) (dk : Measure K), du.IsHaarMeasure ∧ dk.IsHaarMeasure ∧
      G.haar = (M.haar.prod (du.prod dk)).map
        (fun x : M.X × (U × K) => i x.1 * (x.2.1.val * x.2.2.val)) := by
  let := hu.locallyCompactSpace
  let : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let : SecondCountableTopology U := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : SecondCountableTopology Q := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : SecondCountableTopology K := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let du : Measure U := Measure.haar
  let dk : Measure K := Measure.haar
  let dQ := (M.haar.prod du).map F
  have : dQ.IsHaarMeasure := productHaar (G := G) (M := M) i U Q hn F hf du
  obtain ⟨c, hc, h⟩ := CompactFactorization.exists_pos_eq_smul_map_mul_prod G.haar Q hq K hk hQK dQ dk
  refine ⟨du, c • dk, inferInstance, IsHaarMeasure.nnreal_smul dk hc.ne', ?_⟩
  have hprod : dQ.prod dk = ((M.haar.prod du).prod dk).map (Prod.map F id) := by
    unfold dQ
    conv_lhs => rw [← Measure.map_id (μ := dk)]
    exact Measure.map_prod_map _ _ F.continuous.measurable measurable_id
  have hmul : Measurable (fun p : Q × K => p.1.val * p.2.val) :=
    ((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)).measurable
  have hmul' : Measurable (fun x : M.X × (U × K) => i x.1 * (x.2.1.val * x.2.2.val)) :=
    ((i.continuous.comp continuous_fst).mul
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).mul
       (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))).measurable
  rw [h, hprod, Measure.map_map hmul (F.continuous.measurable.prodMap measurable_id),
    Measure.prod_smul_right, Measure.prod_smul_right, Measure.map_smul _ hmul'.aemeasurable,
    ← Measure.prodAssoc_prod, Measure.map_map hmul' MeasurableEquiv.prodAssoc.measurable]
  congr 2
  funext x
  change (F x.1).val * x.2.val = i x.1.1 * (x.1.2.val * x.2.val)
  rw [hf, mul_assoc]

end Langlands.Endoscopy.Classification.PrincipalCuts

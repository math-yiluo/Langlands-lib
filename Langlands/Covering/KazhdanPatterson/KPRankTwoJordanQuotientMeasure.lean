import Langlands.Analysis.Local.CompactFactorizationHaar
import Langlands.Analysis.Local.QuotientNormalizingFunction

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.RankTwoMoments
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open Langlands.QuotientIntegration Langlands.CompactFactorization
open scoped ENNReal NNReal

variable {G X : Type*} [Group G] (Z K : Subgroup G) (a : X → G)

/-- The left coset represented by the product of a section value and a compact factor. -/
def sectionQuotientMap (p : X × (↥K)) : LeftQuotient Z :=
  leftQuotientMap Z (a p.1 * p.2.val)

private theorem quotient_mul (z : Z) (g : G) :
    leftQuotientMap Z (z.val * g) = leftQuotientMap Z g := by
  apply Quotient.sound
  apply QuotientGroup.rightRel_apply.mpr
  simp [mul_inv_rev]

variable [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace (LeftQuotient Z)] [BorelSpace (LeftQuotient Z)]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

private theorem fibre_lintegral (μZ : Measure Z) (w : ℝ≥0) (y : G)
    (hs : μZ.map (fun z => y * z.val) = w • μZ.map (fun z => z.val * y))
    (ρ : G → ℝ≥0∞) (hρ : IsNormalizingFunction Z μZ ρ)
    (φ : LeftQuotient Z → ℝ≥0∞) (hφ : Measurable φ) (k : G) :
    (∫⁻ z : Z, φ (leftQuotientMap Z (y * z.val * k)) * ρ (y * z.val * k) ∂μZ) =
      (w : ℝ≥0∞) * φ (leftQuotientMap Z (y * k)) := by
  have hq : Measurable (leftQuotientMap Z) := (leftQuotient_isOpenQuotientMap Z).continuous.measurable
  have hf : Measurable (fun g : G => φ (leftQuotientMap Z (g*k)) * ρ (g*k)) :=
    ((hφ.comp hq).mul hρ.measurable).comp (continuous_mul_const k).measurable
  have hl : Measurable (fun z : Z => y * z.val) := (continuous_const.mul continuous_subtype_val).measurable
  have hr : Measurable (fun z : Z => z.val * y) := (continuous_subtype_val.mul continuous_const).measurable
  rw [← lintegral_map hf hl,hs,lintegral_smul_measure,lintegral_map hf hr]
  simp only [mul_assoc,quotient_mul]
  have hm : Measurable fun z : Z => ρ (z.val * (y*k)) :=
    hρ.measurable.comp (continuous_subtype_val.mul_const _).measurable
  rw [lintegral_const_mul _ hm,hρ.lintegral_eq_one,mul_one,ENNReal.smul_def,smul_eq_mul]

variable [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]

/-- Descend a compact factorization with a section on the left of the fibre.
The change of order of the section and the fibre gives the density on the base. -/
theorem exists_eq_smul_sectionQuotientMap (B : Subgroup G)
    (hZ : IsClosed (Z : Set G)) (hK : IsCompact (K : Set G)) (hB : IsClosed (B : Set G))
    (hBK : ∀ g : G, ∃ b ∈ B, ∃ k ∈ K, g = b * k)
    (μG : Measure G) [IsHaarMeasure μG] (μZ : Measure Z) [IsMulRightInvariant μZ]
    [IsFiniteMeasureOnCompacts μZ] [IsOpenPosMeasure μZ] (ν : Measure (LeftQuotient Z))
    (hν : IsCompatible Z μG μZ ν) (μX : Measure X) [SFinite μX]
    (μK : Measure K) [IsHaarMeasure μK] (e : X × (↥Z) ≃ₜ (↥B))
    (he : ∀ x z, (e (x,z)).val = a x * z.val) (heμ : IsHaarMeasure ((μX.prod μZ).map e))
    (ha : Continuous a) (w : X → ℝ≥0) (hw : Measurable (fun x => (w x : ℝ≥0∞)))
    (hs : ∀ x, μZ.map (fun z => a x * z.val) = w x • μZ.map (fun z => z.val * a x)) :
    ∃ c : ℝ≥0, 0 < c ∧ ν = c • ((μX.withDensity (fun x => (w x : ℝ≥0∞))).prod μK).map
      (sectionQuotientMap Z K a) := by
  have : LocallyCompactSpace Z := hZ.locallyCompactSpace
  have : LocallyCompactSpace B := hB.locallyCompactSpace
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : SecondCountableTopology Z := TopologicalSpace.Subtype.secondCountableTopology (Z : Set G)
  have : SecondCountableTopology B := TopologicalSpace.Subtype.secondCountableTopology (B : Set G)
  have : SecondCountableTopology K := TopologicalSpace.Subtype.secondCountableTopology (K : Set G)
  obtain ⟨c,hc,hG⟩ := exists_pos_eq_smul_map_mul_prod μG B hB K hK hBK ((μX.prod μZ).map e) μK
  obtain ⟨r,_,hr,_⟩ := exists_continuous_isNormalizingFunction Z hZ μZ
  let ρ : G → ℝ≥0∞ := fun g => r g
  change IsNormalizingFunction Z μZ ρ at hr
  have hq : Measurable (leftQuotientMap Z) := (leftQuotient_isOpenQuotientMap Z).continuous.measurable
  have hπ : Measurable (sectionQuotientMap Z K a) := hq.comp
    ((ha.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)).measurable
  have hmul : Measurable (fun p : (↥B) × (↥K) => p.1.val * p.2.val) :=
    ((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)).measurable
  refine ⟨c,hc,Measure.ext_of_lintegral _ fun φ hφ => ?_⟩
  let f : G → ℝ≥0∞ := fun g => φ (leftQuotientMap Z g) * ρ g
  have hf : Measurable f := (hφ.comp hq).mul hr.measurable
  rw [hν.lintegral_eq_lintegral_mul_comp hZ hr hφ]
  change (∫⁻ g, f g ∂μG) = _
  erw [hG,lintegral_smul_measure,lintegral_smul_measure,lintegral_map hf hmul,lintegral_map hφ hπ,
    lintegral_prod_symm _ (hf.comp hmul).aemeasurable,lintegral_prod_symm _ (hφ.comp hπ).aemeasurable]
  refine congrArg (fun t : ℝ≥0∞ => c • t) (lintegral_congr fun k => ?_)
  have hfk : Measurable (fun b : B => f (b.val * k.val)) :=
    hf.comp (continuous_subtype_val.mul_const _).measurable
  have hφk : Measurable (fun x => φ (sectionQuotientMap Z K a (x,k))) :=
    (hφ.comp hπ).comp (measurable_id.prodMk measurable_const)
  erw [lintegral_map hfk e.continuous.measurable,
    lintegral_prod _ (hfk.comp e.continuous.measurable).aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ hw hφk]
  refine lintegral_congr fun x => ?_
  simp only [Function.comp_apply,he]
  exact fibre_lintegral Z μZ (w x) (a x) (hs x) ρ hr φ hφ k.val

end Langlands.KazhdanPatterson.RankTwoMoments

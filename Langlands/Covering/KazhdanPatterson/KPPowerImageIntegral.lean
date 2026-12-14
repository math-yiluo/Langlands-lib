import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.Group.ClosedSubgroup

/-! # Normalized integrals on a finite-index image -/

namespace Langlands.KazhdanPatterson

open MeasureTheory Set Topology
open scoped NNReal ENNReal

private theorem map_eq_restrict {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure H) [ν.IsHaarMeasure]
    (f : G →* H) (hf : Continuous f) [f.range.FiniteIndex] :
    ∃ c : ℝ≥0, μ.map f = c • ν.restrict (f.range : Set H) := by
  have hK : IsCompact (f.range : Set H) := isCompact_range hf
  have : CompactSpace f.range := isCompact_iff_compactSpace.mp hK
  have : SecondCountableTopology f.range := IsEmbedding.subtypeVal.secondCountableTopology
  have ho := f.range.isOpen_of_isClosed_of_finiteIndex hK.isClosed
  have he : IsOpenEmbedding f.range.subtype := ho.isOpenEmbedding_subtypeVal
  let η := ν.comap f.range.subtype
  have : η.IsHaarMeasure := Measure.IsHaarMeasure.comap (mH := inferInstance) ν he
  have hr : Continuous f.rangeRestrict := hf.subtype_mk _
  have : (μ.map f.rangeRestrict).IsHaarMeasure :=
    Measure.isHaarMeasure_map_of_isFiniteMeasure μ f.rangeRestrict hr f.rangeRestrict_surjective
  let c := Measure.haarScalarFactor (μ.map f.rangeRestrict) η
  have hc : μ.map f.rangeRestrict = c • η := Measure.isMulLeftInvariant_eq_smul _ _
  refine ⟨c, ?_⟩
  have hp : (μ.map f.rangeRestrict).map f.range.subtype = μ.map f := by
    rw [Measure.map_map he.continuous.measurable hr.measurable]
    rfl
  rw [← hp, hc, Measure.map_smul, show η = ν.comap f.range.subtype from rfl,
    he.measurableEmbedding.map_comap]
  change c • ν.restrict (Set.range (Subtype.val : f.range → H)) = _
  rw [Subtype.range_coe]
  exact he.continuous.measurable.aemeasurable

/-- For a function supported on the finite-index image, pulling back by a
continuous homomorphism of compact groups multiplies the normalized integral
by the index. The kernel may be nontrivial. -/
def KPPowerImageIntegralStatement : Prop :=
  ∀ {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [T2Space H] [CompactSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] (μ : Measure G) [μ.IsHaarMeasure]
    (ν : Measure H) [ν.IsHaarMeasure] (f : G →* H), Continuous f → f.range.FiniteIndex →
    ∀ b : H → ℂ, Integrable b ν → (∀ y, y ∉ f.range → b y = 0) →
      ((μ univ).toReal : ℂ)⁻¹ * (∫ x, b (f x) ∂μ) =
        (f.range.index : ℂ) * (((ν univ).toReal : ℂ)⁻¹ * (∫ y, b y ∂ν))

theorem kpPowerImageIntegral : KPPowerImageIntegralStatement := by
  intro G H _ _ _ _ _ _ _ _ _ _ _ _ _ _ μ _ ν _ f hf hfin b hb hz
  obtain ⟨c, hc⟩ := map_eq_restrict μ ν f hf
  have hm : MeasurableSet (f.range : Set H) := (isCompact_range hf).measurableSet
  have hν := f.range.index_mul_measure hm ν
  have hv : (μ univ).toReal * (f.range.index : ℝ) = (c : ℝ) * (ν univ).toReal := by
    rw [← show (μ.map f) univ = μ univ from Measure.map_apply hf.measurable MeasurableSet.univ,
      hc, Measure.smul_apply, Measure.restrict_apply_univ, ← hν]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.smul_def, smul_eq_mul,
      ENNReal.coe_toReal]
    ring
  have hmeas : AEStronglyMeasurable b (μ.map f) := by
    rw [hc]
    exact hb.aestronglyMeasurable.restrict.smul_measure c
  rw [← integral_map hf.measurable.aemeasurable hmeas, hc, integral_smul_nnreal_measure,
    NNReal.smul_def, Complex.real_smul, setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  have hμ0 : (μ univ).toReal ≠ 0 := (ENNReal.toReal_pos (NeZero.ne _)
    (measure_ne_top μ univ)).ne'
  have hν0 : (ν univ).toReal ≠ 0 := (ENNReal.toReal_pos (NeZero.ne _)
    (measure_ne_top ν univ)).ne'
  have hv' : ((μ univ).toReal : ℂ) * f.range.index = (c : ℂ) * (ν univ).toReal := by
    exact_mod_cast hv
  have ha := Complex.ofReal_ne_zero.mpr hμ0
  have hb0 := Complex.ofReal_ne_zero.mpr hν0
  field_simp
  linear_combination -(∫ y, b y ∂ν) * hv'

end Langlands.KazhdanPatterson

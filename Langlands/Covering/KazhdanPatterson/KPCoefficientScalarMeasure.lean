import Langlands.Covering.KazhdanPatterson.KPCoefficientScalarTopology
import Langlands.Covering.KazhdanPatterson.LocalSplitSecondCountable
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! # Normalizing the central measure by coefficients and scalar powers -/

namespace Langlands.KazhdanPatterson

open MeasureTheory
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

private theorem exists_haar_restrict_range {G H : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H] [T2Space H]
    [LocallyCompactSpace H] [SecondCountableTopology H] (β : G →* H)
    (ho : IsOpenMap β) (hp : IsProperMap β.rangeRestrict) (μ : Measure G) [μ.IsHaarMeasure] :
    ∃ ν : Measure H, ν.IsHaarMeasure ∧ ν.restrict (β.range : Set H) = μ.map β := by
  let e := β.range.subtype
  have hopen : IsOpen (β.range : Set H) := ho.isOpen_range
  have he : Topology.IsOpenEmbedding e := hopen.isOpenEmbedding_subtypeVal
  have : LocallyCompactSpace β.range := he.locallyCompactSpace
  have : SecondCountableTopology β.range := he.isEmbedding.secondCountableTopology
  let μ' := μ.map β.rangeRestrict
  have : μ'.IsHaarMeasure := Measure.isHaarMeasure_map μ _ hp.continuous
    β.rangeRestrict_surjective (isProperMap_iff_tendsto_cocompact.mp hp).2
  let η := (Measure.haar : Measure H)
  have : (η.comap e).IsHaarMeasure := Measure.IsHaarMeasure.comap (mH := inferInstance) η he
  let c := Measure.haarScalarFactor μ' (η.comap e)
  have hc : 0 < c := Measure.haarScalarFactor_pos_of_isHaarMeasure _ _
  refine ⟨c • η, Measure.IsHaarMeasure.nnreal_smul η hc.ne', ?_⟩
  have hm : μ'.map e = μ.map β :=
    Measure.map_map he.continuous.measurable hp.continuous.measurable
  have heq : μ' = c • η.comap e := Measure.isMulLeftInvariant_eq_smul _ _
  have hr : Set.range e = (β.range : Set H) := Subtype.range_coe
  rw [← hm, heq, Measure.map_smul c he.continuous.measurable.aemeasurable,
    he.measurableEmbedding.map_comap, hr, Measure.restrict_smul]

/-- The central Haar measure can be chosen to integrate functions supported on the
coefficient and scalar-power subgroup by summing over coefficients and integrating
against the prescribed measure on field units. -/
def KPCoefficientScalarMeasureStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : Type} [CommGroup A] [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    {r n : ℕ} [NeZero n], 0 < r → (n : F) ≠ 0 →
  ∀ (σ : CentralTwoCocycle (GeneralLinear r F) A) (H : Fˣ →* Fˣ →* A) (c : ℤ)
    (hA : ∀ a : A, a ^ n = 1)
    (hσ : ∀ t u : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
    (D : LocalSplitData (projection σ)),
    letI := D.topology
    let β := coefficientScalarPower σ H c hA hσ
    ∀ [MeasurableSpace Fˣ] [BorelSpace Fˣ] [MeasurableSpace (Subgroup.center σ.Extension)]
      [BorelSpace (Subgroup.center σ.Extension)] (μ : Measure Fˣ) [μ.IsHaarMeasure],
    ∃ ν : Measure (Subgroup.center σ.Extension), ν.IsHaarMeasure ∧
      ∀ φ : Subgroup.center σ.Extension → ℂ, Continuous φ → HasCompactSupport φ →
        (∀ x, x ∉ β.range → φ x = 0) → (∫ x, φ x ∂ν) = ∫ z, ∑ a : A, φ (β (a, z)) ∂μ

theorem kpCoefficientScalarMeasure : KPCoefficientScalarMeasureStatement := by
  intro F _ _ _ _ A _ _ _ _ r n _ hr hn σ H c hA hσ D
  let := D.topology
  intro β _ _ _ _ μ _
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := D.t2Space
  have := D.locallyCompactSpace
  have : SecondCountableTopology σ.Extension := localSplit_secondCountableTopology σ D
  have : SecondCountableTopology (Subgroup.center σ.Extension) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  have : SecondCountableTopology F := HarmonicAnalysis.GeneralLocalField.secondCountableTopology F
  have : SecondCountableTopology Fˣ := Units.isEmbedding_val₀.secondCountableTopology
  have := LocalFieldTopology.units_locallyCompactSpace F
  have : SFinite μ := inferInstance
  have hZ : IsClosed (Subgroup.center σ.Extension : Set σ.Extension) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  have : LocallyCompactSpace (Subgroup.center σ.Extension) := hZ.locallyCompactSpace
  borelize A
  have : (Measure.count : Measure A).IsHaarMeasure :=
    { lt_top_of_isCompact := fun _ h => Measure.count_apply_lt_top.mpr h.finite_of_discrete
      toIsMulLeftInvariant := inferInstance
      open_pos := fun _ _ h => Measure.count_ne_zero h }
  obtain ⟨hc, ho, hp⟩ := kpCoefficientScalarTopology hr hn σ H c hA hσ D
  obtain ⟨ν, hν, he⟩ := exists_haar_restrict_range β ho hp (Measure.count.prod μ)
  refine ⟨ν, hν, fun φ hφ hk hz => ?_⟩
  have hi : Integrable φ ((Measure.count.prod μ).map β) := by
    rw [← he]
    exact (hφ.integrable_of_hasCompactSupport hk).restrict
  have hb : Measurable β := hc.measurable
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz, he,
    integral_map hb.aemeasurable hφ.aestronglyMeasurable,
    integral_prod_symm (fun x => φ (β x)) (hi.comp_measurable hb)]
  simp only [integral_count]

end Langlands.KazhdanPatterson

import Langlands.Analysis.Local.QuotientNormalizingFunction
import Langlands.Global.LeftCosetWeilMeasure
import Mathlib.Topology.Maps.Proper.Basic

/-! # Counting covolume with a compact factor -/

noncomputable section

open MeasureTheory Topology
open scoped ENNReal

set_option autoImplicit false

namespace Langlands.QuotientIntegration

universe u v

/-- If the second projection embeds a discrete subgroup of `R × F` into `F`
and `R` is compact, its counting-normalized covolume is the product of the
mass of `R` and the counting-normalized covolume of its image in `F`. -/
abbrev CompactFactorCountCovolumeStatement : Prop :=
  ∀ {R : Type u} [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [T2Space R]
    [CompactSpace R] [SecondCountableTopology R] [MeasurableSpace R] [BorelSpace R]
    {F : Type v} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [T2Space F]
    [LocallyCompactSpace F] [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F]
    (Λ : Subgroup (R × F)) [DiscreteTopology Λ],
    Function.Injective (fun x : Λ => x.val.2) →
    ∀ (μR : Measure R) (μF : Measure F)
      [IsFiniteMeasureOnCompacts μR] [IsFiniteMeasureOnCompacts μF],
    let Δ := Λ.map (MonoidHom.snd R F)
    ∀ [MeasurableSpace (LeftQuotient Λ)] [BorelSpace (LeftQuotient Λ)]
      [MeasurableSpace (LeftQuotient Δ)] [BorelSpace (LeftQuotient Δ)]
      (ν : Measure (LeftQuotient Λ)) (νF : Measure (LeftQuotient Δ)),
      IsCompatible Λ (μR.prod μF) Measure.count ν →
      IsCompatible Δ μF Measure.count νF →
      ν Set.univ = μR Set.univ * νF Set.univ

theorem compactFactorCountCovolume : CompactFactorCountCovolumeStatement.{u, v} := by
  intro R _ _ _ _ _ _ _ _ F _ _ _ _ _ _ _ _ Λ _ hinj μR μF _ _ Δ _ _ _ _ ν νF hν hνF
  have hΛ : IsClosed (Λ : Set (R × F)) := Subgroup.isClosed_of_discreteTopology
  have hval : IsClosedEmbedding (Subtype.val : Λ → R × F) :=
    .subtypeVal (p := fun x : R × F => x ∈ Λ) hΛ
  have hπ : IsClosedEmbedding (fun x : Λ => x.val.2) :=
    .of_continuous_injective_isClosedMap (continuous_snd.comp continuous_subtype_val) hinj
      (isClosedMap_snd_of_compactSpace.comp hval.isClosedMap)
  have hRange : Set.range (fun x : Λ => x.val.2) = (Δ : Set F) := by
    ext x
    exact ⟨fun ⟨y, hy⟩ => ⟨y, y.property, hy⟩, fun ⟨y, hy, hx⟩ => ⟨⟨y, hy⟩, hx⟩⟩
  have hΔ : IsClosed (Δ : Set F) := hRange ▸ hπ.isClosed_range
  have hdΛ : IsDiscrete (Λ : Set (R × F)) := SetLike.isDiscrete_iff_discreteTopology.mpr inferInstance
  have hdΔ : IsDiscrete (Δ : Set F) := hRange ▸ hπ.isEmbedding.isInducing.isDiscrete_range
  let := Langlands.Global.LeftCosetSpace.isFiniteMeasureOnCompacts_count Λ hdΛ
  let := Langlands.Global.LeftCosetSpace.isFiniteMeasureOnCompacts_count Δ hdΔ
  let : (Measure.count : Measure Δ).IsOpenPosMeasure :=
    ⟨fun _ _ h => Measure.count_ne_zero h⟩
  obtain ⟨ρ, _, hρ, _⟩ :=
    exists_continuous_isNormalizingFunction Δ hΔ (Measure.count : Measure Δ)
  let f : F → ℝ≥0∞ := fun x => ρ x
  change IsNormalizingFunction Δ Measure.count f at hρ
  let ρprod : R × F → ℝ≥0∞ := f ∘ Prod.snd
  let π := (MonoidHom.snd R F).subgroupMap Λ
  let e : Λ ≃ Δ := Equiv.ofBijective π
    ⟨fun _ _ h => hinj (congrArg Subtype.val h), MonoidHom.subgroupMap_surjective _ _⟩
  have hρprod : IsNormalizingFunction Λ Measure.count ρprod := by
    refine (isNormalizingFunction_count_iff Λ ρprod).2
      ⟨hρ.measurable.comp measurable_snd, fun g => ?_⟩
    calc
      (∑' x : Λ, ρprod (x.val * g)) = ∑' x : Δ, f (x.val * g.2) :=
        e.tsum_eq (fun x : Δ => f (x.val * g.2))
      _ = 1 := ((isNormalizingFunction_count_iff Δ f).1 hρ).2 g.2
  have hmΛ : ν Set.univ = ∫⁻ x, ρprod x ∂(μR.prod μF) := by
    rw [hν.eq_map_withDensity hΛ hρprod,
      Measure.map_apply (f := leftQuotientMap Λ) continuous_quotient_mk'.measurable
        MeasurableSet.univ]
    simp [withDensity_apply]
  have hmΔ : νF Set.univ = ∫⁻ x, f x ∂μF := by
    rw [hνF.eq_map_withDensity hΔ hρ,
      Measure.map_apply (f := leftQuotientMap Δ) continuous_quotient_mk'.measurable
        MeasurableSet.univ]
    simp [withDensity_apply]
  rw [hmΛ, hmΔ, lintegral_prod ρprod hρprod.measurable.aemeasurable]
  simp only [ρprod, Function.comp_apply, lintegral_const, mul_comm]

end Langlands.QuotientIntegration

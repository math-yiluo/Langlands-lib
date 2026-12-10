import Langlands.Analysis.Local.QuotientNormalizingFunction
import Langlands.Group.OpenHomLeftQuotient

/-! # Transport of quotient measures along open subgroup embeddings -/

noncomputable section

namespace Langlands.QuotientIntegration

open Function MeasureTheory MeasureTheory.Measure Topology
open scoped ENNReal

private theorem lintegral_eq_lintegral_comap_of_zero {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {j : X → Y} (hj : MeasurableEmbedding j)
    (μ : Measure Y) {F : Y → ℝ≥0∞} (hF : ∀ y ∉ Set.range j, F y = 0) :
    ∫⁻ y, F y ∂μ = ∫⁻ x, F (j x) ∂μ.comap j := by
  have hr := hj.measurableSet_range
  calc
    ∫⁻ y, F y ∂μ = ∫⁻ y in Set.range j, F y ∂μ := by
      rw [← lintegral_indicator hr]
      refine lintegral_congr fun y => ?_
      by_cases hy : y ∈ Set.range j
      · rw [Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy, hF y hy]
    _ = _ := by rw [← hj.map_comap, hj.lintegral_map]

variable {G D : Type*} [Group G] [TopologicalSpace G] [Group D] [TopologicalSpace D]

variable (f : G →* D) (Δ : Subgroup D)
  [MeasurableSpace Δ] [BorelSpace Δ] [MeasurableSpace (Δ.comap f)] [BorelSpace (Δ.comap f)]
  (hf : IsOpenEmbedding f)

include hf in
private theorem measurableEmbedding_subgroupComap :
    MeasurableEmbedding (f.subgroupComap Δ) := by
  have hj : IsOpenEmbedding (f.subgroupComap Δ) := hf.restrictPreimage (Δ : Set D)
  exact hj.measurableEmbedding

include hf in
/-- Counting measure pulls back to counting measure along the restriction
of an open group embedding to the preimage of a subgroup. -/
theorem comap_count_subgroupComap :
    (Measure.count : Measure Δ).comap (f.subgroupComap Δ) = Measure.count := by
  have hj := measurableEmbedding_subgroupComap f Δ hf
  ext S hS
  rw [Measure.comap_apply _ hj.injective (fun _ hs => hj.measurableSet_image.mpr hs) _ hS,
    count_injective_image' hj.injective hS (hj.measurableSet_image.mpr hS)]

variable [IsTopologicalGroup G] [IsTopologicalGroup D] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace D] [BorelSpace D]
  (hcover : ∀ y : D, ∃ x : G, y * (f x)⁻¹ ∈ Δ)
  {μΓ : Measure (Δ.comap f)} {μΔ : Measure Δ} [μΔ.IsMulRightInvariant]

include hf hcover in
omit [IsTopologicalGroup G] in
private theorem isNormalizingFunction_extend_of_openHom
    (hμΓ : μΔ.comap (f.subgroupComap Δ) = μΓ)
    {ρ : G → ℝ≥0∞} (hρ : IsNormalizingFunction (Δ.comap f) μΓ ρ) :
    IsNormalizingFunction Δ μΔ (extend f ρ 0) := by
  let j := f.subgroupComap Δ
  have hj : MeasurableEmbedding j := measurableEmbedding_subgroupComap f Δ hf
  refine ⟨hf.measurableEmbedding.measurable_extend hρ.measurable measurable_const, fun y => ?_⟩
  obtain ⟨x, hx⟩ := hcover y
  let d : Δ := ⟨y * (f x)⁻¹, hx⟩
  have hd : (d : D) * f x = y := by simp [d, mul_assoc]
  rw [← hd]
  simp_rw [← mul_assoc, ← Subgroup.coe_mul]
  rw [lintegral_mul_right_eq_self (μ := μΔ) (fun z : Δ => extend f ρ 0 (z.val * f x)) d]
  calc
    _ = ∫⁻ z : Δ.comap f, extend f ρ 0 ((j z : D) * f x) ∂μΔ.comap j := by
      refine lintegral_eq_lintegral_comap_of_zero hj μΔ fun z hz => ?_
      refine extend_apply' ρ (fun _ : D => 0) (z.val * f x) ?_
      rintro ⟨w, hw⟩
      have hzw : f (w * x⁻¹) = z := by simp [hw, mul_assoc]
      have hwΔ : w * x⁻¹ ∈ Δ.comap f := by
        change f (w * x⁻¹) ∈ Δ
        rw [hzw]
        exact z.property
      exact hz ⟨⟨w * x⁻¹, hwΔ⟩, Subtype.ext hzw⟩
    _ = 1 := by
      rw [show μΔ.comap j = μΓ from hμΓ, ← hρ.lintegral_eq_one x]
      exact lintegral_congr fun z => by
        change extend f ρ 0 (f z * f x) = ρ (z.val * x)
        rw [← map_mul, hf.injective.extend_apply]

variable [MeasurableSpace (LeftQuotient (Δ.comap f))] [BorelSpace (LeftQuotient (Δ.comap f))]
  [MeasurableSpace (LeftQuotient Δ)] [BorelSpace (LeftQuotient Δ)]

/-- Transport a measure on the source quotient by the homeomorphism induced by
an open embedding whose image meets every coset of `Δ`. -/
def mapLeftQuotientMeasureOfOpenHom (νG : Measure (LeftQuotient (Δ.comap f))) :
    Measure (LeftQuotient Δ) :=
  νG.map (leftQuotientHomeomorphOfOpenHom f (Δ.comap f) Δ rfl hf.continuous hf.isOpenMap hcover)

variable [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [T2Space D] [LocallyCompactSpace D] [SecondCountableTopology D]
  {μG : Measure G} {μD : Measure D} [IsFiniteMeasureOnCompacts μG]
  [IsFiniteMeasureOnCompacts μD] [μΓ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μΓ]
  [μΓ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μΔ]

/-- When the ambient and subgroup measures on the source are restrictions
of those on the target, compatible quotient measures agree under the
homeomorphism of their coset spaces. -/
theorem IsCompatible.mapLeftQuotientMeasureOfOpenHom_eq
    (hΔ : IsClosed (Δ : Set D)) (hμG : μD.comap f = μG)
    (hμΓ : μΔ.comap (f.subgroupComap Δ) = μΓ)
    {νG : Measure (LeftQuotient (Δ.comap f))} {νD : Measure (LeftQuotient Δ)}
    (hνG : IsCompatible (Δ.comap f) μG μΓ νG) (hνD : IsCompatible Δ μD μΔ νD) :
    mapLeftQuotientMeasureOfOpenHom f Δ hf hcover νG = νD := by
  let e := leftQuotientHomeomorphOfOpenHom f (Δ.comap f) Δ rfl hf.continuous hf.isOpenMap hcover
  have hΓ : IsClosed (Δ.comap f : Set G) := hΔ.preimage hf.continuous
  obtain ⟨ρ₀, -, hρ₀, -⟩ := exists_continuous_isNormalizingFunction (Δ.comap f) hΓ μΓ
  let ρ : G → ℝ≥0∞ := fun x => ρ₀ x
  have hρ : IsNormalizingFunction (Δ.comap f) μΓ ρ := hρ₀
  have hρ' := isNormalizingFunction_extend_of_openHom f Δ hf hcover hμΓ hρ
  apply Measure.ext_of_lintegral
  intro F hF
  change ∫⁻ q, F q ∂νG.map e = ∫⁻ q, F q ∂νD
  rw [lintegral_map hF e.continuous.measurable]
  change ∫⁻ q, (F ∘ e) q ∂νG = ∫⁻ q, F q ∂νD
  rw [hνG.lintegral_eq_lintegral_mul_comp hΓ hρ (hF.comp e.continuous.measurable),
    hνD.lintegral_eq_lintegral_mul_comp hΔ hρ' hF,
    lintegral_eq_lintegral_comap_of_zero hf.measurableEmbedding μD, hμG]
  · refine lintegral_congr fun x => ?_
    simp only [comp_apply, e, leftQuotientHomeomorphOfOpenHom_mk, hf.injective.extend_apply]
  · intro y hy
    have hzero : extend f ρ 0 y = 0 := extend_apply' ρ (fun _ : D => 0) y hy
    rw [hzero, mul_zero]

end Langlands.QuotientIntegration

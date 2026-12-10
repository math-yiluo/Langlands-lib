import Langlands.Analysis.Local.QuotientInStages
import Langlands.Analysis.Local.VectorFiltrationHaarModulusProof

/-! # Total mass of compatible quotient measures in stages -/

noncomputable section

namespace Langlands.QuotientIntegration

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {Z H : Subgroup G} [MeasurableSpace Z] [BorelSpace Z] [MeasurableSpace H] [BorelSpace H]
  [MeasurableSpace (LeftQuotient Z)] [BorelSpace (LeftQuotient Z)]
  [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
  [MeasurableSpace (Z.subgroupOf H)] [BorelSpace (Z.subgroupOf H)]
  [MeasurableSpace (LeftQuotient (Z.subgroupOf H))] [BorelSpace (LeftQuotient (Z.subgroupOf H))]
  {μG : Measure G} [IsFiniteMeasureOnCompacts μG]
  {μZ : Measure Z} [μZ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μZ] [μZ.IsOpenPosMeasure]
  {μH : Measure H} [μH.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μH]
  {μZH : Measure (Z.subgroupOf H)} [μZH.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μZH]
  {νZ : Measure (LeftQuotient Z)} {νH : Measure (LeftQuotient H)}
  {νZH : Measure (LeftQuotient (Z.subgroupOf H))}

omit [MeasurableSpace (LeftQuotient Z)] [BorelSpace (LeftQuotient Z)]
  [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
  [μZ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μZ] [μZ.IsOpenPosMeasure]
  [μH.IsMulRightInvariant] in
private theorem lintegral_normalizingFunction_subgroup
    (hZ : IsClosed (Z : Set G)) (hH : IsClosed (H : Set G)) (hZH : Z ≤ H)
    (hμZ : Measure.map (HaarModulus.VectorFiltration.subgroupOfContinuousMulEquiv hZH) μZH = μZ)
    (hνZH : IsCompatible (Z.subgroupOf H) μH μZH νZH)
    {ρ : G → ℝ≥0∞} (hρ : IsNormalizingFunction Z μZ ρ) (g : G) :
    ∫⁻ h : H, ρ (h.val * g) ∂μH = νZH Set.univ := by
  have : LocallyCompactSpace H := hH.locallyCompactSpace
  have : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology (H : Set G)
  have hZHc : IsClosed (Z.subgroupOf H : Set H) := hZ.preimage continuous_subtype_val
  let e := HaarModulus.VectorFiltration.subgroupOfContinuousMulEquiv hZH
  have hm : Measurable fun h : H => ρ (h.val * g) :=
    hρ.measurable.comp (continuous_subtype_val.mul_const g).measurable
  rw [hνZH.lintegral_eq_lintegral_quotientAverageENNReal hZHc _ hm, ← lintegral_one]
  refine lintegral_congr fun q => ?_
  induction q using Quotient.inductionOn with
  | h x =>
    rw [quotientAverageENNReal_mk, ← hρ.lintegral_eq_one (x.val * g), ← hμZ]
    change (∫⁻ z : Z.subgroupOf H, ρ (((z.val * x : H) : G) * g) ∂μZH) =
      ∫⁻ z : Z, ρ (z.val * (x.val * g)) ∂Measure.map e μZH
    have hm' : Measurable fun z : Z => ρ (z.val * (x.val * g)) :=
      hρ.measurable.comp (continuous_subtype_val.mul_const (x.val * g)).measurable
    have he : Measurable (⇑e) := e.continuous.measurable
    rw [lintegral_map hm' he]
    simp only [Subgroup.coe_mul, mul_assoc]
    rfl

/-- For `Z ≤ H ≤ G` closed, the total mass of `Z \ G` is the product of those of
`(Z.subgroupOf H) \ H` and `H \ G` under the three compatible quotient measures. -/
theorem IsCompatible.measure_univ_stages_of_haar
    (hZ : IsClosed (Z : Set G)) (hH : IsClosed (H : Set G)) (hZH : Z ≤ H)
    (hμZ : Measure.map (HaarModulus.VectorFiltration.subgroupOfContinuousMulEquiv hZH) μZH = μZ)
    (hνZ : IsCompatible Z μG μZ νZ) (hνH : IsCompatible H μG μH νH)
    (hνZH : IsCompatible (Z.subgroupOf H) μH μZH νZH) :
    νZ Set.univ = νZH Set.univ * νH Set.univ := by
  obtain ⟨ρ₀, -, hρ, -⟩ := exists_continuous_isNormalizingFunction Z hZ μZ
  let ρ : G → ℝ≥0∞ := fun g => ρ₀ g
  calc
    νZ Set.univ = ∫⁻ g, ρ g ∂μG := by
      rw [hνZ.lintegral_eq_lintegral_quotientAverageENNReal hZ ρ hρ.measurable, ← lintegral_one]
      refine lintegral_congr fun q => ?_
      induction q using Quotient.inductionOn with
      | h g => exact (hρ.lintegral_eq_one g).symm
    _ = νZH Set.univ * νH Set.univ := by
      rw [hνH.lintegral_eq_lintegral_quotientAverageENNReal hH ρ hρ.measurable, ← lintegral_const]
      refine lintegral_congr fun q => ?_
      induction q using Quotient.inductionOn with
      | h g => exact lintegral_normalizingFunction_subgroup hZ hH hZH hμZ hνZH hρ g

end Langlands.QuotientIntegration

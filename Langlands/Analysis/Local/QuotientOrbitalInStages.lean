import Langlands.Analysis.Local.NestedQuotientFiberBound
import Langlands.Analysis.Local.QuotientHaarInStages
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # Disintegration of Haar quotient measures in stages -/

noncomputable section

namespace Langlands.QuotientIntegration

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Topology
open scoped ENNReal NNReal ProbabilityTheory

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {Z H : Subgroup G}

section Normalizers

variable
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace Z] [BorelSpace Z]
  [MeasurableSpace H] [BorelSpace H]
  [MeasurableSpace (Z.subgroupOf H)] [BorelSpace (Z.subgroupOf H)]
  {μZ : Measure Z} {μZH : Measure (Z.subgroupOf H)}

private theorem isNormalizingFunction_subgroupOf
    (hZH : Z ≤ H)
    (hμZ : Measure.map (HaarModulus.VectorFiltration.subgroupOfContinuousMulEquiv hZH) μZH = μZ)
    {ρ : G → ℝ≥0∞} (hρ : IsNormalizingFunction Z μZ ρ) (g : G) :
    IsNormalizingFunction (Z.subgroupOf H) μZH (fun h : H => ρ (h.val * g)) := by
  refine ⟨hρ.measurable.comp (continuous_subtype_val.mul_const g).measurable, fun x => ?_⟩
  let e := HaarModulus.VectorFiltration.subgroupOfContinuousMulEquiv hZH
  rw [← hρ.lintegral_eq_one (x.val * g), ← hμZ]
  change (∫⁻ z : Z.subgroupOf H, ρ (((z.val * x : H) : G) * g) ∂μZH) =
    ∫⁻ z : Z, ρ (z.val * (x.val * g)) ∂Measure.map e μZH
  have hm : Measurable (fun z : Z => ρ (z.val * (x.val * g))) :=
    hρ.measurable.comp (continuous_subtype_val.mul_const (x.val * g)).measurable
  have he : Measurable (⇑e) := e.continuous.measurable
  rw [lintegral_map hm he]
  simp only [Subgroup.coe_mul, mul_assoc]
  rfl

end Normalizers

variable [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace H] [BorelSpace H]
  [MeasurableSpace (LeftQuotient Z)] [BorelSpace (LeftQuotient Z)]

variable [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
  {μH : Measure H} [μH.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μH]

private theorem orbitKernel_isSFinite
    (hH : IsClosed (H : Set G)) [SFinite μH] :
    IsSFiniteKernel (orbitKernel H hH μH) := by
  apply kernel_isSFinite_of_compact_finite
  intro q C hC
  induction q using Quotient.inductionOn with
  | h g =>
    have he : IsClosedEmbedding (fun h : H => h.val * g) :=
      (Homeomorph.mulRight g).isClosedEmbedding.comp hH.isClosedEmbedding_subtypeVal
    rw [orbitKernel_mk, Measure.map_apply he.continuous.measurable hC.measurableSet]
    exact (he.isCompact_preimage hC).measure_lt_top.ne

variable [SFinite μH]

/-- Weight the ordinary coset kernel by a density on `G` and project to `Z \ G`. -/
def quotientInStagesKernel (hH : IsClosed (H : Set G)) (ρ : G → ℝ≥0) :
    Kernel (LeftQuotient H) (LeftQuotient Z) :=
  letI := orbitKernel_isSFinite (μH := μH) hH
  ((orbitKernel H hH μH).withDensity (fun _ x => ρ x)).map (leftQuotientMap Z)

instance instIsSFiniteKernelQuotientInStagesKernel
    (hH : IsClosed (H : Set G)) (ρ : G → ℝ≥0) :
    IsSFiniteKernel (quotientInStagesKernel (Z := Z) (μH := μH) hH ρ) := by
  have := orbitKernel_isSFinite (μH := μH) hH
  unfold quotientInStagesKernel
  infer_instance

private theorem quotientInStagesKernel_apply (hH : IsClosed (H : Set G))
    {ρ : G → ℝ≥0} (hρm : Measurable (fun g => (ρ g : ℝ≥0∞))) (q : LeftQuotient H) :
    quotientInStagesKernel (Z := Z) (μH := μH) hH ρ q =
      ((orbitKernel H hH μH q).withDensity (fun g => ρ g)).map (leftQuotientMap Z) := by
  have := orbitKernel_isSFinite (μH := μH) hH
  have hπ : Measurable (leftQuotientMap Z) := continuous_quotient_mk'.measurable
  have hm : Measurable
      (Function.uncurry (fun (_ : LeftQuotient H) (g : G) => (ρ g : ℝ≥0∞))) :=
    hρm.comp measurable_snd
  rw [quotientInStagesKernel, Kernel.map_apply _ hπ, Kernel.withDensity_apply _ hm]

variable [MeasurableSpace Z] [BorelSpace Z] [MeasurableSpace (Z.subgroupOf H)]
  [BorelSpace (Z.subgroupOf H)] [MeasurableSpace (LeftQuotient (Z.subgroupOf H))]
  [BorelSpace (LeftQuotient (Z.subgroupOf H))]
  {μZ : Measure Z} {μZH : Measure (Z.subgroupOf H)}
  [μZH.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μZH]
  {νZH : Measure (LeftQuotient (Z.subgroupOf H))}

/-- At `H g` the weighted coset measure is the pushforward of the compatible
measure on the intermediate quotient by `(Z ∩ H) h ↦ Z (h g)`. -/
theorem IsCompatible.quotientInStagesKernel_mk
    (hZ : IsClosed (Z : Set G)) (hH : IsClosed (H : Set G)) (hZH : Z ≤ H)
    (hμZ : Measure.map (HaarModulus.VectorFiltration.subgroupOfContinuousMulEquiv hZH) μZH = μZ)
    (hνZH : IsCompatible (Z.subgroupOf H) μH μZH νZH)
    {ρ : G → ℝ≥0} (hρ : IsNormalizingFunction Z μZ (fun g => ρ g)) (g : G) :
    quotientInStagesKernel (Z := Z) (μH := μH) hH ρ (leftQuotientMap H g) =
      νZH.map (relativeLeftQuotientMap Z H g) := by
  have : LocallyCompactSpace H := hH.locallyCompactSpace
  have : SecondCountableTopology H :=
    TopologicalSpace.Subtype.secondCountableTopology (H : Set G)
  have hZHc : IsClosed (Z.subgroupOf H : Set H) := hZ.preimage continuous_subtype_val
  have hπ : Measurable (leftQuotientMap Z) := continuous_quotient_mk'.measurable
  have hπ' : Measurable (leftQuotientMap (Z.subgroupOf H)) :=
    continuous_quotient_mk'.measurable
  rw [quotientInStagesKernel_apply hH hρ.measurable,
    show orbitKernel H hH μH (leftQuotientMap H g) = _ from orbitKernel_mk H hH μH g,
    hνZH.eq_map_withDensity hZHc (isNormalizingFunction_subgroupOf hZH hμZ hρ g)]
  ext s hs
  have hm := (continuous_relativeLeftQuotientMap Z H g).measurable
  have hf := hm hs
  rw [Measure.map_apply hπ hs, withDensity_apply _ (hπ hs), ← lintegral_indicator (hπ hs),
    lintegral_map (hρ.measurable.indicator (hπ hs))
      (continuous_subtype_val.mul_const g).measurable,
    Measure.map_apply hm hs,
    Measure.map_apply hπ' hf, withDensity_apply _ (hπ' hf), ← lintegral_indicator (hπ' hf)]
  rfl

variable [μZ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μZ]
  {μG : Measure G} [IsFiniteMeasureOnCompacts μG]
  {νZ : Measure (LeftQuotient Z)} {νH : Measure (LeftQuotient H)}

omit [MeasurableSpace (Z.subgroupOf H)] [BorelSpace (Z.subgroupOf H)]
  [MeasurableSpace (LeftQuotient (Z.subgroupOf H))] [BorelSpace (LeftQuotient (Z.subgroupOf H))] in
/-- Integrating the weighted coset measures over `H \ G` gives the compatible
measure on `Z \ G`. -/
theorem IsCompatible.quotientInStagesKernel_comp
    (hZ : IsClosed (Z : Set G)) (hH : IsClosed (H : Set G))
    (hνZ : IsCompatible Z μG μZ νZ) (hνH : IsCompatible H μG μH νH)
    {ρ : G → ℝ≥0} (hρ : IsNormalizingFunction Z μZ (fun g => ρ g)) :
    quotientInStagesKernel (Z := Z) (μH := μH) hH ρ ∘ₘ νH = νZ := by
  have : LocallyCompactSpace H := hH.locallyCompactSpace
  have hπ : Measurable (leftQuotientMap Z) := continuous_quotient_mk'.measurable
  ext s hs
  have hf := hρ.measurable.indicator (hπ hs)
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), hνZ.eq_map_withDensity hZ hρ,
    Measure.map_apply hπ hs, withDensity_apply _ (hπ hs), ← lintegral_indicator (hπ hs),
    ← orbitKernel_comp H hH μH μG νH hνH,
    Measure.lintegral_bind (orbitKernel H hH μH).aemeasurable hf.aemeasurable]
  refine lintegral_congr fun q => ?_
  rw [quotientInStagesKernel_apply hH hρ.measurable,
    Measure.map_apply hπ hs, withDensity_apply _ (hπ hs), lintegral_indicator (hπ hs)]

/-- A nonnegative quotient integrand can first be integrated on each intermediate
quotient and then over `H \ G`. -/
theorem IsCompatible.lintegral_in_stages
    (hZ : IsClosed (Z : Set G)) (hH : IsClosed (H : Set G)) (hZH : Z ≤ H)
    [μZ.IsOpenPosMeasure]
    (hμZ : Measure.map (HaarModulus.VectorFiltration.subgroupOfContinuousMulEquiv hZH) μZH = μZ)
    (hνZ : IsCompatible Z μG μZ νZ) (hνH : IsCompatible H μG μH νH)
    (hνZH : IsCompatible (Z.subgroupOf H) μH μZH νZH)
    (F : LeftQuotient Z → ℝ≥0∞) (hF : Measurable F) (A : LeftQuotient H → ℝ≥0∞)
    (hA : ∀ g, A (leftQuotientMap H g) =
      ∫⁻ q, F (relativeLeftQuotientMap Z H g q) ∂νZH) :
    ∫⁻ q, F q ∂νZ = ∫⁻ p, A p ∂νH := by
  obtain ⟨ρ₀, -, hρ, -⟩ := exists_continuous_isNormalizingFunction Z hZ μZ
  rw [← hνZ.quotientInStagesKernel_comp hZ hH hνH hρ,
    Measure.lintegral_bind (Kernel.aemeasurable _) hF.aemeasurable]
  refine lintegral_congr fun p => ?_
  induction p using Quotient.inductionOn with
  | h g =>
    change (∫⁻ q, F q ∂quotientInStagesKernel (μH := μH) hH ρ₀ (leftQuotientMap H g)) =
      A (leftQuotientMap H g)
    rw [hνZH.quotientInStagesKernel_mk hZ hH hZH hμZ hρ g,
      lintegral_map hF (continuous_relativeLeftQuotientMap Z H g).measurable, hA]

variable {E : Type*} [NormedAddCommGroup E]

/-- Absolute convergence on `Z \ G` is equivalent to finiteness of the integral
of the fiberwise absolute integrals. -/
theorem IsCompatible.integrable_in_stages_iff
    (hZ : IsClosed (Z : Set G)) (hH : IsClosed (H : Set G)) (hZH : Z ≤ H)
    [μZ.IsOpenPosMeasure]
    (hμZ : Measure.map (HaarModulus.VectorFiltration.subgroupOfContinuousMulEquiv hZH) μZH = μZ)
    (hνZ : IsCompatible Z μG μZ νZ) (hνH : IsCompatible H μG μH νH)
    (hνZH : IsCompatible (Z.subgroupOf H) μH μZH νZH)
    (F : LeftQuotient Z → E) (hF : StronglyMeasurable F) (A : LeftQuotient H → ℝ≥0∞)
    (hA : ∀ g, A (leftQuotientMap H g) =
      ∫⁻ q, ‖F (relativeLeftQuotientMap Z H g q)‖ₑ ∂νZH) :
    Integrable F νZ ↔ (∫⁻ p, A p ∂νH) < ⊤ := by
  simp only [Integrable, hF.aestronglyMeasurable, true_and, hasFiniteIntegral_iff_enorm]
  rw [hνZ.lintegral_in_stages hZ hH hZH hμZ hνH hνZH _ hF.enorm A hA]

/-- The Bochner integral on `Z \ G` equals the integral of the intermediate
quotient integrals. -/
theorem IsCompatible.integral_in_stages
    [NormedSpace ℝ E] [SFinite νH]
    (hZ : IsClosed (Z : Set G)) (hH : IsClosed (H : Set G)) (hZH : Z ≤ H)
    [μZ.IsOpenPosMeasure]
    (hμZ : Measure.map (HaarModulus.VectorFiltration.subgroupOfContinuousMulEquiv hZH) μZH = μZ)
    (hνZ : IsCompatible Z μG μZ νZ) (hνH : IsCompatible H μG μH νH)
    (hνZH : IsCompatible (Z.subgroupOf H) μH μZH νZH)
    (F : LeftQuotient Z → E) (hF : StronglyMeasurable F) (hiF : Integrable F νZ)
    (A : LeftQuotient H → E) (hA : ∀ g, A (leftQuotientMap H g) =
      ∫ q, F (relativeLeftQuotientMap Z H g q) ∂νZH) :
    ∫ q, F q ∂νZ = ∫ p, A p ∂νH := by
  obtain ⟨ρ, -, hρ, -⟩ := exists_continuous_isNormalizingFunction Z hZ μZ
  let κ := quotientInStagesKernel (Z := Z) (μH := μH) hH ρ
  have hcomp : κ ∘ₘ νH = νZ := hνZ.quotientInStagesKernel_comp hZ hH hνH hρ
  have hi : Integrable F ((κ ∘ₖ Kernel.const Unit νH) ()) := by
    rwa [Kernel.comp_const, Kernel.const_apply, hcomp]
  calc
    ∫ q, F q ∂νZ = ∫ q, F q ∂(κ ∘ₖ Kernel.const Unit νH) () := by
      rw [Kernel.comp_const, Kernel.const_apply, hcomp]
    _ = ∫ p, ∫ q, F q ∂κ p ∂νH := Kernel.integral_comp hi
    _ = ∫ p, A p ∂νH := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      induction p using Quotient.inductionOn with
      | h g =>
        change (∫ q, F q ∂κ (leftQuotientMap H g)) = A (leftQuotientMap H g)
        rw [show κ (leftQuotientMap H g) = _ from
          hνZH.quotientInStagesKernel_mk hZ hH hZH hμZ hρ g,
          integral_map_of_stronglyMeasurable
            (continuous_relativeLeftQuotientMap Z H g).measurable hF, hA]

end Langlands.QuotientIntegration

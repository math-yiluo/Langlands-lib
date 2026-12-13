import Langlands.Analysis.Local.QuotientCompactOpenOrbitProof
import Langlands.Analysis.Local.QuotientFiniteFiber
import Langlands.Analysis.Local.QuotientMass
import Langlands.Analysis.Local.QuotientOrbitalInStages

/-! # Integration of compact-subgroup-invariant functions supported over one orbit -/

noncomputable section

namespace Langlands.QuotientIntegration

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {Z H : Subgroup G}
variable {E : Type v}

private theorem exists_relativeLeftQuotientMap_eq_on_compactOpenOrbit
    (J : OpenSubgroup G) (f : LeftQuotient Z → E)
    (hf : ∀ (k : J) q, f (rightTranslate Z (k : G) q) = f q)
    {g : G} (hg : leftQuotientMap H g ∈ compactOpenQuotientOrbit H J) :
    ∃ h : H, ∀ q, f (relativeLeftQuotientMap Z H g q) =
      f (relativeLeftQuotientMap Z H 1 (rightTranslate (Z.subgroupOf H) h q)) := by
  obtain ⟨k, hk, hkg⟩ := hg
  have hrel : QuotientGroup.rightRel H k g := Quotient.exact hkg
  let h : H := ⟨g * k⁻¹, QuotientGroup.rightRel_apply.mp hrel⟩
  have he : g = h.val * k := (inv_mul_cancel_right _ _).symm
  refine ⟨h, fun q => ?_⟩
  induction q using Quotient.inductionOn with
  | h l =>
    change f (leftQuotientMap Z (l.val * g)) = f (leftQuotientMap Z ((l * h : H).val * 1))
    rw [Subgroup.coe_mul, mul_one, he, ← mul_assoc]
    exact hf ⟨k, hk⟩ (leftQuotientMap Z (l.val * h.val))

variable [NormedAddCommGroup E]

omit [IsTopologicalGroup G] in
private theorem relativeLeftQuotientMap_eq_zero_off_compactOpenOrbit (hZH : Z ≤ H)
    (J : OpenSubgroup G) (f : LeftQuotient Z → E)
    (hf : Function.support f ⊆ leftQuotientProjection hZH ⁻¹' compactOpenQuotientOrbit H J)
    {g : G} (hg : leftQuotientMap H g ∉ compactOpenQuotientOrbit H J)
    (q : LeftQuotient (Z.subgroupOf H)) : f (relativeLeftQuotientMap Z H g q) = 0 := by
  induction q using Quotient.inductionOn with
  | h h =>
    change f (leftQuotientMap Z (h.val * g)) = 0
    by_contra hn
    have hm := hf (show leftQuotientMap Z (h.val * g) ∈ Function.support f from hn)
    exact hg (by simpa only [Set.mem_preimage, leftQuotientProjection_mk,
      leftQuotientMap_subgroup_mul] using hm)

/-- For a function on `Z \ G` invariant under right translation by a compact open
subgroup `J`, support over the image of `J` in `H \ G` reduces integration to
`Z \ H` with a factor given by the mass of that image. -/
def QuotientIntegralSupportStatement
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {Z H : Subgroup G}
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace Z] [BorelSpace Z]
    [MeasurableSpace H] [BorelSpace H]
    [MeasurableSpace (Z.subgroupOf H)] [BorelSpace (Z.subgroupOf H)]
    [MeasurableSpace (LeftQuotient Z)] [BorelSpace (LeftQuotient Z)]
    [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
    [MeasurableSpace (LeftQuotient (Z.subgroupOf H))] [BorelSpace (LeftQuotient (Z.subgroupOf H))]
    {μG : Measure G} [IsFiniteMeasureOnCompacts μG]
    {μH : Measure H} [IsFiniteMeasureOnCompacts μH] [μH.IsMulRightInvariant]
    [SFinite μH] {μZ : Measure Z} [μZ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μZ]
    [μZ.IsOpenPosMeasure] {μZH : Measure (Z.subgroupOf H)} [μZH.IsMulRightInvariant]
    [IsFiniteMeasureOnCompacts μZH] {νZ : Measure (LeftQuotient Z)} {νH : Measure (LeftQuotient H)}
    [SFinite νH] {νZH : Measure (LeftQuotient (Z.subgroupOf H))}
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (hZH : Z ≤ H) : Prop :=
  IsClosed (Z : Set G) → IsClosed (H : Set G) →
  Measure.map (HaarModulus.VectorFiltration.subgroupOfContinuousMulEquiv hZH) μZH = μZ →
  IsCompatible Z μG μZ νZ → IsCompatible H μG μH νH → IsCompatible (Z.subgroupOf H) μH μZH νZH →
  ∀ (J : OpenSubgroup G), IsCompact (J : Set G) → ∀ f : LeftQuotient Z → E,
    StronglyMeasurable f →
    Function.support f ⊆ leftQuotientProjection hZH ⁻¹' compactOpenQuotientOrbit H J →
    (∀ (k : J) q, f (rightTranslate Z (k : G) q) = f q) →
    (Integrable f νZ ↔ Integrable (f ∘ relativeLeftQuotientMap Z H 1) νZH) ∧
      (∫ q, f q ∂νZ) = νH.real (compactOpenQuotientOrbit H J) •
        ∫ q, f (relativeLeftQuotientMap Z H 1 q) ∂νZH

variable [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace Z] [BorelSpace Z]
  [MeasurableSpace H] [BorelSpace H]
  [MeasurableSpace (Z.subgroupOf H)] [BorelSpace (Z.subgroupOf H)]
  [MeasurableSpace (LeftQuotient Z)] [BorelSpace (LeftQuotient Z)]
  [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
  [MeasurableSpace (LeftQuotient (Z.subgroupOf H))] [BorelSpace (LeftQuotient (Z.subgroupOf H))]
  {μG : Measure G} [IsFiniteMeasureOnCompacts μG]
  {μH : Measure H} [IsFiniteMeasureOnCompacts μH] [μH.IsMulRightInvariant]
  [SFinite μH] {μZ : Measure Z} [μZ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μZ]
  [μZ.IsOpenPosMeasure] {μZH : Measure (Z.subgroupOf H)} [μZH.IsMulRightInvariant]
  [IsFiniteMeasureOnCompacts μZH] {νZ : Measure (LeftQuotient Z)} {νH : Measure (LeftQuotient H)}
  [SFinite νH] {νZH : Measure (LeftQuotient (Z.subgroupOf H))}
  [NormedSpace ℝ E] [CompleteSpace E]

/-- Integration in stages has a constant fiber integral over the image of `J`
and a zero fiber integral elsewhere. -/
theorem quotientIntegralSupport (hZH : Z ≤ H) :
    QuotientIntegralSupportStatement (μG := μG) (μH := μH) (μZ := μZ) (μZH := μZH)
      (νZ := νZ) (νH := νH) (νZH := νZH) (E := E) hZH := by
  classical
  intro hZ hH hμZ hνZ hνH hνZH J hJ f hf hsupport hJinv
  let V := compactOpenQuotientOrbit H J
  have hV : MeasurableSet V := (isOpen_compactOpenQuotientOrbit H J).measurableSet
  obtain ⟨hpos, hfin⟩ := hνH.compactOpenQuotientOrbit_mass J hJ
  let R (g : G) := relativeLeftQuotientMap Z H g
  let f₀ := f ∘ R 1
  have hf₀ : StronglyMeasurable f₀ :=
    hf.comp_measurable (continuous_relativeLeftQuotientMap Z H 1).measurable
  let a := ∫⁻ q, ‖f₀ q‖ₑ ∂νZH
  let A := V.indicator (fun _ => a)
  have hA (g : G) : A (leftQuotientMap H g) = ∫⁻ q, ‖f (R g q)‖ₑ ∂νZH := by
    change A (leftQuotientMap H g) = ∫⁻ q, ‖f (relativeLeftQuotientMap Z H g q)‖ₑ ∂νZH
    by_cases hg : leftQuotientMap H g ∈ V
    · rw [show A (leftQuotientMap H g) = a from Set.indicator_of_mem hg _]
      obtain ⟨h, ht⟩ := exists_relativeLeftQuotientMap_eq_on_compactOpenOrbit J f hJinv hg
      simp_rw [ht]
      exact ((hνZH.right_invariant h).lintegral_comp hf₀.enorm).symm
    · rw [show A (leftQuotientMap H g) = 0 from Set.indicator_of_notMem hg _]
      simp_rw [relativeLeftQuotientMap_eq_zero_off_compactOpenOrbit hZH J f hsupport hg,
        enorm_zero, lintegral_zero]
  have hi : Integrable f νZ ↔ Integrable f₀ νZH := by
    rw [hνZ.integrable_in_stages_iff hZ hH hZH hμZ hνH hνZH f hf A hA]
    change (∫⁻ q, V.indicator (fun _ => a) q ∂νH) < ⊤ ↔ _
    rw [lintegral_indicator_const hV, Integrable, hasFiniteIntegral_iff_enorm]
    simp only [hf₀.aestronglyMeasurable, true_and]
    exact ⟨fun h => ENNReal.lt_top_of_mul_ne_top_left h.ne hpos.ne',
      fun h => ENNReal.mul_lt_top h hfin⟩
  refine ⟨hi, ?_⟩
  change (∫ q, f q ∂νZ) = νH.real V • ∫ q, f₀ q ∂νZH
  by_cases h : Integrable f νZ
  · let b := ∫ q, f₀ q ∂νZH
    let B := V.indicator (fun _ => b)
    have hB (g : G) : B (leftQuotientMap H g) = ∫ q, f (R g q) ∂νZH := by
      change B (leftQuotientMap H g) = ∫ q, f (relativeLeftQuotientMap Z H g q) ∂νZH
      by_cases hg : leftQuotientMap H g ∈ V
      · rw [show B (leftQuotientMap H g) = b from Set.indicator_of_mem hg _]
        obtain ⟨y, ht⟩ := exists_relativeLeftQuotientMap_eq_on_compactOpenOrbit J f hJinv hg
        simp_rw [ht]
        exact ((hνZH.right_invariant y).integral_comp
          (rightTranslate (Z.subgroupOf H) y).toMeasurableEquiv.measurableEmbedding f₀).symm
      · rw [show B (leftQuotientMap H g) = 0 from Set.indicator_of_notMem hg _]
        simp_rw [relativeLeftQuotientMap_eq_zero_off_compactOpenOrbit hZH J f hsupport hg,
          integral_zero]
    rw [hνZ.integral_in_stages hZ hH hZH hμZ hνH hνZH f hf h B hB]
    exact integral_indicator_const b hV
  · rw [integral_undef h, integral_undef (mt hi.mpr h), smul_zero]

end Langlands.QuotientIntegration

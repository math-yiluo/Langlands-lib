import Langlands.Analysis.Local.QuotientFiniteFiber
import Langlands.Analysis.Local.QuotientOrbitalInStages
import Langlands.Analysis.Local.QuotientRightShear

/-! # Integration in stages with a compactly supported weight -/

noncomputable section

namespace Langlands.QuotientIntegration

open Function MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Topology
open scoped CompactlySupported ProbabilityTheory

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {Z H : Subgroup G}

private theorem isClosedEmbedding_relativeLeftQuotientMap_one
    (hH : IsClosed (H : Set G)) (hZH : Z ≤ H) :
    IsClosedEmbedding (relativeLeftQuotientMap Z H (1 : G)) := by
  let r := relativeLeftQuotientMap Z H (1 : G)
  have hi : Function.Injective r := by
    intro p q hpq
    induction p using Quotient.inductionOn with
    | h x =>
      induction q using Quotient.inductionOn with
      | h y =>
        apply Quotient.sound
        apply QuotientGroup.rightRel_apply.mpr
        change r (leftQuotientMap (Z.subgroupOf H) x) =
          r (leftQuotientMap (Z.subgroupOf H) y) at hpq
        have he : leftQuotientMap Z x.val = leftQuotientMap Z y.val := by
          simpa only [r, relativeLeftQuotientMap_mk, mul_one] using hpq
        have hr : QuotientGroup.rightRel Z x.val y.val := Quotient.exact he
        change y.val * x.val⁻¹ ∈ Z
        exact QuotientGroup.rightRel_apply.mp hr
  have hc : IsClosedMap r := by
    intro S hS
    let πH := leftQuotientMap (Z.subgroupOf H)
    let πG := leftQuotientMap Z
    apply (leftQuotient_isOpenQuotientMap Z).isQuotientMap.isClosed_preimage.mp
    have he : πG ⁻¹' (r '' S) = (Subtype.val : H → G) '' (πH ⁻¹' S) := by
      ext g
      constructor
      · rintro ⟨q, hq, heq⟩
        induction q using Quotient.inductionOn with
        | h h =>
          change r (leftQuotientMap (Z.subgroupOf H) h) = πG g at heq
          have he : πG h.val = πG g := by
            simpa only [r, relativeLeftQuotientMap_mk, mul_one] using heq
          have hr : QuotientGroup.rightRel Z h.val g := Quotient.exact he
          have hz : g * h.val⁻¹ ∈ Z := QuotientGroup.rightRel_apply.mp hr
          have hg : g ∈ H := by
            simpa only [inv_mul_cancel_right] using H.mul_mem (hZH hz) h.property
          refine ⟨⟨g, hg⟩, ?_, rfl⟩
          change πH ⟨g, hg⟩ ∈ S
          have he' : πH h = πH ⟨g, hg⟩ :=
            Quotient.sound (QuotientGroup.rightRel_apply.mpr hz)
          exact he' ▸ hq
      · rintro ⟨h, hh, rfl⟩
        exact ⟨πH h, hh, by simp only [r, πH, πG, relativeLeftQuotientMap_mk, mul_one]⟩
    rw [he]
    exact hH.isClosedEmbedding_subtypeVal.isClosedMap _
      (hS.preimage (leftQuotient_isOpenQuotientMap _).continuous)
  exact IsClosedEmbedding.of_continuous_injective_isClosedMap
    (continuous_relativeLeftQuotientMap Z H 1) hi hc

private theorem relativeLeftQuotientMap_eq_rightTranslate (g : G)
    (q : LeftQuotient (Z.subgroupOf H)) :
    relativeLeftQuotientMap Z H g q = rightTranslate Z g (relativeLeftQuotientMap Z H 1 q) := by
  induction q using Quotient.inductionOn with
  | h h =>
    change leftQuotientMap Z (h.val * g) = rightTranslate Z g (leftQuotientMap Z (h.val * 1))
    rw [mul_one]
    rfl

variable [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace Z] [BorelSpace Z]
  [MeasurableSpace H] [BorelSpace H]
  [MeasurableSpace (Z.subgroupOf H)] [BorelSpace (Z.subgroupOf H)]
  [MeasurableSpace (LeftQuotient Z)] [BorelSpace (LeftQuotient Z)]
  [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
  [MeasurableSpace (LeftQuotient (Z.subgroupOf H))] [BorelSpace (LeftQuotient (Z.subgroupOf H))]
  {μG : Measure G} [IsFiniteMeasureOnCompacts μG]
  {μH : Measure H} [IsFiniteMeasureOnCompacts μH] [μH.IsMulRightInvariant]
  {μZ : Measure Z} [μZ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μZ] [μZ.IsOpenPosMeasure]
  {μZH : Measure (Z.subgroupOf H)} [μZH.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μZH]
  {νZ : Measure (LeftQuotient Z)} {νH : Measure (LeftQuotient H)}
  {νZH : Measure (LeftQuotient (Z.subgroupOf H))}

/-- A compactly supported weight transfers all compact quotient integrands whose
support projects into a subset of the outer quotient on which the weight has average one. -/
def QuotientCompactDescentStatement
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {Z H : Subgroup G}
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] [MeasurableSpace Z] [BorelSpace Z] [MeasurableSpace H] [BorelSpace H]
    [MeasurableSpace (Z.subgroupOf H)] [BorelSpace (Z.subgroupOf H)]
    [MeasurableSpace (LeftQuotient Z)] [BorelSpace (LeftQuotient Z)]
    [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
    [MeasurableSpace (LeftQuotient (Z.subgroupOf H))] [BorelSpace (LeftQuotient (Z.subgroupOf H))]
    {μG : Measure G} [IsFiniteMeasureOnCompacts μG] {μH : Measure H} [IsFiniteMeasureOnCompacts μH]
    [μH.IsMulRightInvariant] {μZ : Measure Z} [μZ.IsMulRightInvariant]
    [IsFiniteMeasureOnCompacts μZ] [μZ.IsOpenPosMeasure] {μZH : Measure (Z.subgroupOf H)}
    [μZH.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μZH] {νZ : Measure (LeftQuotient Z)}
    {νH : Measure (LeftQuotient H)} {νZH : Measure (LeftQuotient (Z.subgroupOf H))} (hZH : Z ≤ H) : Prop :=
  IsClosed (Z : Set G) → IsClosed (H : Set G) →
  Measure.map (HaarModulus.VectorFiltration.subgroupOfContinuousMulEquiv hZH) μZH = μZ →
  IsCompatible Z μG μZ νZ → IsCompatible H μG μH νH →
  IsCompatible (Z.subgroupOf H) μH μZH νZH →
  ∀ (K : Set (LeftQuotient H)) (b : C_c(G, ℝ)),
    (∀ g, leftQuotientMap H g ∈ K → (∫ h : H, b (h.val * g) ∂μH) = 1) →
    ∀ F : C_c(LeftQuotient Z, ℂ), support F ⊆ leftQuotientProjection hZH ⁻¹' K →
      (∫ q, F q ∂νZ) = ∫ q, ∫ g, b g • F (relativeLeftQuotientMap Z H g q) ∂μG ∂νZH

/-- Apply the Weil formulas to a compact weight of fiber average one on the support. -/
theorem quotientCompactDescent (hZH : Z ≤ H) :
    QuotientCompactDescentStatement (μG := μG) (μH := μH) (μZ := μZ) (μZH := μZH)
      (νZ := νZ) (νH := νH) (νZH := νZH) hZH := by
  intro hZ hH hμZ hνZ hνH hνZH K b hbK F hF
  let : T2Space (LeftQuotient Z) := leftQuotient_t2Space Z hZ
  let : T2Space (LeftQuotient H) := leftQuotient_t2Space H hH
  let : LocallyCompactSpace H := hH.locallyCompactSpace
  let : SecondCountableTopology H :=
    TopologicalSpace.Subtype.secondCountableTopology (H : Set G)
  let : LocallyCompactSpace (LeftQuotient H) := leftQuotient_locallyCompactSpace H
  let : LocallyCompactSpace (LeftQuotient (Z.subgroupOf H)) := leftQuotient_locallyCompactSpace _
  let : SecondCountableTopology (LeftQuotient H) :=
    (leftQuotient_isOpenQuotientMap H).secondCountableTopology
  let : SecondCountableTopology (LeftQuotient (Z.subgroupOf H)) :=
    (leftQuotient_isOpenQuotientMap (Z.subgroupOf H)).secondCountableTopology
  let : νZ.Regular := hνZ.regular
  let : νH.Regular := hνH.regular
  let : νZH.Regular := hνZH.regular
  let R (g : G) (q : LeftQuotient (Z.subgroupOf H)) := relativeLeftQuotientMap Z H g q
  let r := relativeLeftQuotientMap Z H (1 : G)
  let e (p : G × LeftQuotient (Z.subgroupOf H)) : G × LeftQuotient Z := rightShear Z (p.1, r p.2)
  have he : IsClosedEmbedding e := (rightShear Z).isClosedEmbedding.comp
    ((Homeomorph.refl G).isClosedEmbedding.prodMap
      (isClosedEmbedding_relativeLeftQuotientMap_one hH hZH))
  have he₂ (g : G) (q : LeftQuotient (Z.subgroupOf H)) : (e (g, q)).2 = R g q :=
    (relativeLeftQuotientMap_eq_rightTranslate g q).symm
  let J (p : G × LeftQuotient (Z.subgroupOf H)) := b p.1 • F (R p.1 p.2)
  have hJrep : J = (fun p : G × LeftQuotient Z => b p.1 • F p.2) ∘ e := by
    funext p
    rcases p with ⟨g,q⟩
    simp only [J, Function.comp_apply, he₂]
    rfl
  have hJc : Continuous J := by
    rw [hJrep]
    exact ((b.continuous.comp continuous_fst).smul (F.continuous.comp continuous_snd)).comp
      he.continuous
  have hJs : HasCompactSupport J := by
    rw [hJrep]
    apply HasCompactSupport.comp_isClosedEmbedding _ he
    apply HasCompactSupport.of_support_subset_isCompact
      (b.hasCompactSupport.prod F.hasCompactSupport)
    intro p hp
    change b p.1 • F p.2 ≠ 0 at hp
    refine ⟨subset_tsupport b (fun h => hp (by rw [h, zero_smul])),
      subset_tsupport F (fun h => hp (by rw [h, smul_zero]))⟩
  have hiJ : Integrable J (μG.prod νZH) := hJc.integrable_of_hasCompactSupport hJs
  let A₀ (g : G) := ∫ q, F (R g q) ∂νZH
  have hAinv (h : H) (g : G) : A₀ (h.val * g) = A₀ g := by
    calc
      _ = ∫ q, F (R g (rightTranslate (Z.subgroupOf H) h q)) ∂νZH := by
        apply integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
        induction q using Quotient.inductionOn with
        | h k =>
          change F (leftQuotientMap Z (k.val * (h.val * g))) =
            F (leftQuotientMap Z ((k.val * h.val) * g))
          rw [mul_assoc]
      _ = A₀ g := (hνZH.right_invariant h).integral_comp
        (rightTranslate (Z.subgroupOf H) h).toMeasurableEquiv.measurableEmbedding
        (fun q => F (R g q))
  let A := descend H A₀ hAinv
  have hA (g : G) : A (leftQuotientMap H g) = A₀ g := rfl
  have hA0 (g : G) (hg : leftQuotientMap H g ∉ K) : A₀ g = 0 := by
    apply integral_eq_zero_of_ae
    refine Filter.Eventually.of_forall fun q => ?_
    induction q using Quotient.inductionOn with
    | h k =>
      by_contra hf
      have hm := hF hf
      change leftQuotientMap H (k.val * g) ∈ K at hm
      have heq : leftQuotientMap H (k.val * g) = leftQuotientMap H g := by
        apply Quotient.sound
        apply QuotientGroup.rightRel_apply.mpr
        simpa only [mul_inv_rev, mul_assoc, mul_inv_cancel_left] using H.inv_mem k.property
      exact hg (heq ▸ hm)
  let B (g : G) := b g • A₀ g
  have hBm : StronglyMeasurable B := by
    simpa only [B, A₀, J, integral_smul] using
      hJc.stronglyMeasurable.integral_prod_right' (ν := νZH)
  have hBi : Integrable B μG := by
    simpa only [B, A₀, J, integral_smul] using hiJ.integral_prod_left
  let κ := orbitKernel H hH μH
  have hκ : κ ∘ₘ νH = μG := orbitKernel_comp H hH μH μG νH hνH
  have hiter : (∫ g, B g ∂μG) = ∫ p, ∫ g, B g ∂κ p ∂νH := by
    rw [← hκ, Measure.comp_eq_comp_const_apply] at hBi ⊢
    simpa only [Kernel.const_apply] using Kernel.integral_comp hBi
  have hB (g : G) : (∫ g', B g' ∂κ (leftQuotientMap H g)) = A₀ g := by
    rw [show κ (leftQuotientMap H g) = _ from orbitKernel_mk H hH μH g,
      integral_map_of_stronglyMeasurable (continuous_subtype_val.mul_const g).measurable hBm]
    simp only [B, hAinv, integral_smul_const]
    by_cases hg : leftQuotientMap H g ∈ K
    · rw [hbK g hg, one_smul]
    · rw [hA0 g hg, smul_zero]
  calc
    (∫ q, F q ∂νZ) = ∫ p, A p ∂νH := hνZ.integral_in_stages hZ hH hZH hμZ hνH hνZH
      F F.continuous.stronglyMeasurable (F.continuous.integrable_of_hasCompactSupport F.hasCompactSupport) A hA
    _ = ∫ p, ∫ g, B g ∂κ p ∂νH := by
      apply integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      induction p using Quotient.inductionOn with
      | h g => exact (hA g).trans (hB g).symm
    _ = ∫ g, B g ∂μG := hiter.symm
    _ = ∫ q, ∫ g, J (g,q) ∂μG ∂νZH := by
      simp only [B, A₀, ← integral_smul]
      exact (integral_prod J hiJ).symm.trans (integral_prod_symm J hiJ)

end Langlands.QuotientIntegration

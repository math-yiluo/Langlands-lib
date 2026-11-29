import Langlands.Analysis.Local.QuotientNormalizingFunction

/-! # Pushforward between nested left quotients with finite fiber mass -/

noncomputable section

namespace Langlands.QuotientIntegration

open MeasureTheory Set _root_.Topology
open scoped ENNReal

universe u

variable {G : Type u} [Group G] {H L : Subgroup G}

/-- The left-coset projection along an inclusion of subgroups. -/
def leftQuotientProjection (hle : L ≤ H) : LeftQuotient L → LeftQuotient H :=
  descend L (leftQuotientMap H) (fun l g => by
    apply Quotient.sound
    apply QuotientGroup.rightRel_apply.mpr
    rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
    exact H.inv_mem (hle l.property))

@[simp]
theorem leftQuotientProjection_mk (hle : L ≤ H) (g : G) :
    leftQuotientProjection hle (leftQuotientMap L g) = leftQuotientMap H g := rfl

theorem continuous_leftQuotientProjection [TopologicalSpace G] [IsTopologicalGroup G]
    (hle : L ≤ H) : Continuous (leftQuotientProjection hle) :=
  (leftQuotient_isOpenQuotientMap L).isQuotientMap.continuous_iff.mpr
    (leftQuotient_isOpenQuotientMap H).continuous

variable [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace H] [BorelSpace H] [MeasurableSpace L] [BorelSpace L]
  [MeasurableSpace (L.subgroupOf H)] [BorelSpace (L.subgroupOf H)]
  [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
  [MeasurableSpace (LeftQuotient L)] [BorelSpace (LeftQuotient L)]
  [MeasurableSpace (LeftQuotient (L.subgroupOf H))] [BorelSpace (LeftQuotient (L.subgroupOf H))]

/-- For compatible quotient measures, projecting from `L \ G` to `H \ G` scales the
measure by the finite total mass of `(L ∩ H) \ H`, using the same measure on `L` in both
quotient constructions. -/
theorem IsCompatible.map_leftQuotientProjection (hle : L ≤ H)
    (hH : IsClosed (H : Set G)) (hL : IsClosed (L : Set G))
    {μG : Measure G} [IsFiniteMeasureOnCompacts μG]
    {μH : Measure H} [IsFiniteMeasureOnCompacts μH] [μH.IsMulRightInvariant]
    {μL : Measure L} [IsFiniteMeasureOnCompacts μL] [μL.IsMulRightInvariant] [μL.IsOpenPosMeasure]
    {μLH : Measure (L.subgroupOf H)} [IsFiniteMeasureOnCompacts μLH] [μLH.IsMulRightInvariant]
    (hμLH : MeasurePreserving (Subgroup.subgroupOfEquivOfLe hle) μLH μL)
    {νH : Measure (LeftQuotient H)} (hνH : IsCompatible H μG μH νH)
    {νL : Measure (LeftQuotient L)} (hνL : IsCompatible L μG μL νL)
    {νLH : Measure (LeftQuotient (L.subgroupOf H))}
    (hνLH : IsCompatible (L.subgroupOf H) μH μLH νLH) (hfin : νLH univ ≠ ⊤) :
    νL.map (leftQuotientProjection hle) = νLH univ • νH := by
  have : LocallyCompactSpace H := hH.locallyCompactSpace
  have : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology (H : Set G)
  have hLH : IsClosed (L.subgroupOf H : Set H) := hL.preimage continuous_subtype_val
  obtain ⟨ρ, -, hρ, -⟩ := exists_continuous_isNormalizingFunction L hL μL
  let c := νLH univ
  have hc : c ≠ 0 := Measure.measure_univ_ne_zero.mpr hνLH.nonzero
  have hmass (g : G) : (∫⁻ h : H, ρ (h.val * g) ∂μH) = c := by
    have hm : Measurable (fun h : H => (ρ (h.val * g) : ℝ≥0∞)) :=
      hρ.measurable.comp (continuous_subtype_val.mul_const g).measurable
    rw [hνLH.lintegral_eq_lintegral_quotientAverageENNReal hLH _ hm]
    change _ = νLH univ
    rw [← lintegral_one]
    apply lintegral_congr
    intro q
    induction q using Quotient.inductionOn with
    | h a =>
      rw [quotientAverageENNReal_mk]
      have hg : Measurable (fun l : L => (ρ (l.val * (a.val * g)) : ℝ≥0∞)) :=
        hρ.measurable.comp (continuous_subtype_val.mul_const (a.val * g)).measurable
      change (∫⁻ l : L.subgroupOf H, ρ ((l.val.val * a.val) * g) ∂μLH) = 1
      simp_rw [mul_assoc]
      change (∫⁻ l : L.subgroupOf H, ρ (((Subgroup.subgroupOfEquivOfLe hle l : L) : G) *
        (a.val * g)) ∂μLH) = 1
      rw [← lintegral_map hg hμLH.measurable, hμLH.map_eq, hρ.lintegral_eq_one]
  have hρH : IsNormalizingFunction H μH (fun g => ρ g / c) := by
    refine ⟨hρ.measurable.div_const _, fun g => ?_⟩
    simp_rw [div_eq_mul_inv]
    have hg : Measurable (fun h : H => (ρ (h.val * g) : ℝ≥0∞)) :=
      hρ.measurable.comp (continuous_subtype_val.mul_const g).measurable
    rw [lintegral_mul_const _ hg, hmass g, ENNReal.mul_inv_cancel hc hfin]
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf (continuous_leftQuotientProjection hle).measurable, lintegral_smul_measure]
  let F := f ∘ leftQuotientMap H
  have hF : Measurable F := hf.comp (leftQuotient_isOpenQuotientMap H).continuous.measurable
  have hFH : ∀ h : H, ∀ g, F (h.val * g) = F g := by
    intro h g
    apply congrArg f
    apply Quotient.sound
    apply QuotientGroup.rightRel_apply.mpr
    simp [mul_inv_rev]
  have hFL : ∀ l : L, ∀ g, F (l.val * g) = F g := fun l g => hFH ⟨l.val, hle l.property⟩ g
  have hHdesc : descend H F hFH = f := by
    funext q
    induction q using Quotient.inductionOn with
    | h g => rfl
  have hLdesc : descend L F hFL = f ∘ leftQuotientProjection hle := by
    funext q
    induction q using Quotient.inductionOn with
    | h g => rfl
  change (∫⁻ q, (f ∘ leftQuotientProjection hle) q ∂νL) = c * ∫⁻ q, f q ∂νH
  rw [← hLdesc, ← hHdesc, hνL.lintegral_descend_eq hL hρ F hF hFL,
    hνH.lintegral_descend_eq hH hρH F hF hFH]
  simp_rw [div_eq_mul_inv, ← mul_assoc]
  have hprod : Measurable (fun g : G => F g * (ρ g : ℝ≥0∞)) := hF.mul hρ.measurable
  rw [lintegral_mul_const _ hprod, mul_left_comm,
    ENNReal.mul_inv_cancel hc hfin, mul_one]

end Langlands.QuotientIntegration

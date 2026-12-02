import Langlands.Analysis.Local.QuotientNormalizingFunction

/-! # Bounding an integral on a nested quotient by its relative fibers -/

noncomputable section

namespace Langlands.QuotientIntegration

open MeasureTheory Set
open scoped ENNReal

universe u

variable {G : Type u} [Group G] {H L : Subgroup G}

/-- For a representative `g`, the relative left quotient maps to the fiber
over `H g` by sending the class of `h` to `L h g`. -/
def relativeLeftQuotientMap (L H : Subgroup G) (g : G) :
    LeftQuotient (L.subgroupOf H) → LeftQuotient L :=
  descend (L.subgroupOf H) (fun h => leftQuotientMap L (h.val * g)) (fun l h => by
    symm
    apply Quotient.sound
    apply QuotientGroup.rightRel_apply.mpr
    change ((l.val.val * h.val) * g) * (h.val * g)⁻¹ ∈ L
    rw [mul_assoc l.val.val, mul_inv_cancel_right]
    exact l.property)

@[simp]
theorem relativeLeftQuotientMap_mk (g : G) (h : H) :
    relativeLeftQuotientMap L H g (leftQuotientMap (L.subgroupOf H) h) =
      leftQuotientMap L (h.val * g) := rfl

theorem continuous_relativeLeftQuotientMap [TopologicalSpace G] [IsTopologicalGroup G]
    (L H : Subgroup G) (g : G) : Continuous (relativeLeftQuotientMap L H g) := by
  apply (leftQuotient_isOpenQuotientMap (L.subgroupOf H)).isQuotientMap.continuous_iff.mpr
  exact (leftQuotient_isOpenQuotientMap L).continuous.comp (continuous_subtype_val.mul_const g)

variable [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H]
  [MeasurableSpace L] [BorelSpace L] [MeasurableSpace (L.subgroupOf H)] [BorelSpace (L.subgroupOf H)]
  [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
  [MeasurableSpace (LeftQuotient L)] [BorelSpace (LeftQuotient L)]
  [MeasurableSpace (LeftQuotient (L.subgroupOf H))] [BorelSpace (LeftQuotient (L.subgroupOf H))]

/-- Pointwise bounds on relative fiber integrals give the corresponding
global bound for measures with compatible Weil normalizations. -/
def NestedQuotientFiberBoundProperty (hle : L ≤ H)
    (μG : Measure G) (μH : Measure H) [μH.IsMulRightInvariant]
    (μL : Measure L) [μL.IsMulRightInvariant]
    (μLH : Measure (L.subgroupOf H)) [μLH.IsMulRightInvariant]
    (νH : Measure (LeftQuotient H)) (νL : Measure (LeftQuotient L))
    (νLH : Measure (LeftQuotient (L.subgroupOf H))) : Prop :=
  IsClosed (H : Set G) → IsClosed (L : Set G) →
  MeasurePreserving (Subgroup.subgroupOfEquivOfLe hle) μLH μL →
  IsCompatible H μG μH νH → IsCompatible L μG μL νL →
  IsCompatible (L.subgroupOf H) μH μLH νLH →
  ∀ (f : LeftQuotient L → ℝ≥0∞), Measurable f →
  ∀ (b : LeftQuotient H → ℝ≥0∞),
    (∀ g : G, (∫⁻ q, f (relativeLeftQuotientMap L H g q) ∂νLH) ≤ b (leftQuotientMap H g)) →
    (∫⁻ q, f q ∂νL) ≤ ∫⁻ q, b q ∂νH

/-- Pointwise bounds on relative fiber integrals give the corresponding
global bound for measures with compatible Weil normalizations. -/
def NestedQuotientFiberBoundStatement
    {G : Type u} [Group G] {H L : Subgroup G} [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] [MeasurableSpace H] [BorelSpace H] [MeasurableSpace L] [BorelSpace L]
    [MeasurableSpace (L.subgroupOf H)] [BorelSpace (L.subgroupOf H)]
    [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
    [MeasurableSpace (LeftQuotient L)] [BorelSpace (LeftQuotient L)]
    [MeasurableSpace (LeftQuotient (L.subgroupOf H))] [BorelSpace (LeftQuotient (L.subgroupOf H))]
    (hle : L ≤ H) (μG : Measure G) [IsFiniteMeasureOnCompacts μG] (μH : Measure H)
    [IsFiniteMeasureOnCompacts μH] [μH.IsMulRightInvariant] (μL : Measure L)
    [IsFiniteMeasureOnCompacts μL] [μL.IsMulRightInvariant] [μL.IsOpenPosMeasure]
    (μLH : Measure (L.subgroupOf H)) [IsFiniteMeasureOnCompacts μLH] [μLH.IsMulRightInvariant]
    (νH : Measure (LeftQuotient H)) (νL : Measure (LeftQuotient L))
    (νLH : Measure (LeftQuotient (L.subgroupOf H))) : Prop :=
  IsClosed (H : Set G) → IsClosed (L : Set G) →
  MeasurePreserving (Subgroup.subgroupOfEquivOfLe hle) μLH μL →
  IsCompatible H μG μH νH → IsCompatible L μG μL νL →
  IsCompatible (L.subgroupOf H) μH μLH νLH →
  ∀ (f : LeftQuotient L → ℝ≥0∞), Measurable f →
  ∀ (b : LeftQuotient H → ℝ≥0∞),
    (∀ g : G, (∫⁻ q, f (relativeLeftQuotientMap L H g q) ∂νLH) ≤ b (leftQuotientMap H g)) →
    (∫⁻ q, f q ∂νL) ≤ ∫⁻ q, b q ∂νH

theorem nestedQuotientFiberBound (hle : L ≤ H)
    (μG : Measure G) [IsFiniteMeasureOnCompacts μG]
    (μH : Measure H) [IsFiniteMeasureOnCompacts μH] [μH.IsMulRightInvariant]
    (μL : Measure L) [IsFiniteMeasureOnCompacts μL] [μL.IsMulRightInvariant] [μL.IsOpenPosMeasure]
    (μLH : Measure (L.subgroupOf H)) [IsFiniteMeasureOnCompacts μLH] [μLH.IsMulRightInvariant]
    (νH : Measure (LeftQuotient H)) (νL : Measure (LeftQuotient L))
    (νLH : Measure (LeftQuotient (L.subgroupOf H))) :
    NestedQuotientFiberBoundStatement hle μG μH μL μLH νH νL νLH := by
  intro hH hL hTransport hνH hνL hνLH f hf b hBound
  have : LocallyCompactSpace H := hH.locallyCompactSpace
  have : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology (H : Set G)
  have hLH : IsClosed (L.subgroupOf H : Set H) := hL.preimage continuous_subtype_val
  obtain ⟨ρ, _, hρ, _⟩ := exists_continuous_isNormalizingFunction L hL μL
  let F (g : G) := f (leftQuotientMap L g)
  have hFm : Measurable F := hf.comp (leftQuotient_isOpenQuotientMap L).continuous.measurable
  have hF (l : L) (g : G) : F (l.val * g) = F g := by
    apply congrArg f
    apply Quotient.sound
    apply QuotientGroup.rightRel_apply.mpr
    simp
  have hDesc : descend L F hF = f := by
    funext q
    induction q using Quotient.inductionOn with
    | h g => rfl
  rw [← hDesc, hνL.lintegral_descend_eq hL hρ F hFm hF,
    hνH.lintegral_eq_lintegral_quotientAverageENNReal hH (fun g => F g * (ρ g : ℝ≥0∞))
      (hFm.mul hρ.measurable)]
  apply lintegral_mono
  intro q
  induction q using Quotient.inductionOn with
  | h g =>
    rw [quotientAverageENNReal_mk]
    let ρg (h : H) : ℝ≥0∞ := ρ (h.val * g)
    have hρg : IsNormalizingFunction (L.subgroupOf H) μLH ρg := by
      refine ⟨hρ.measurable.comp (continuous_subtype_val.mul_const g).measurable,
        fun h => ?_⟩
      have hm : Measurable (fun l : L => (ρ (l.val * (h.val * g)) : ℝ≥0∞)) :=
        hρ.measurable.comp (continuous_subtype_val.mul_const (h.val * g)).measurable
      change (∫⁻ l : L.subgroupOf H, ρ ((l.val.val * h.val) * g) ∂μLH) = 1
      simp_rw [mul_assoc]
      change (∫⁻ l : L.subgroupOf H,
        ρ (((Subgroup.subgroupOfEquivOfLe hle l : L) : G) * (h.val * g)) ∂μLH) = 1
      rw [← lintegral_map hm hTransport.measurable, hTransport.map_eq, hρ.lintegral_eq_one]
    let Fg (h : H) := F (h.val * g)
    have hFgm : Measurable Fg := hFm.comp (continuous_subtype_val.mul_const g).measurable
    have hFg (l : L.subgroupOf H) (h : H) : Fg (l.val * h) = Fg h := by
      change F ((l.val.val * h.val) * g) = F (h.val * g)
      rw [mul_assoc]
      exact hF ⟨l.val.val, l.property⟩ _
    change (∫⁻ h, Fg h * ρg h ∂μH) ≤ b (leftQuotientMap H g)
    rw [← hνLH.lintegral_descend_eq hLH hρg Fg hFgm hFg]
    have hEq : descend (L.subgroupOf H) Fg hFg = f ∘ relativeLeftQuotientMap L H g := by
      funext q
      induction q using Quotient.inductionOn with
      | h h => rfl
    rw [hEq]
    exact hBound g

end Langlands.QuotientIntegration

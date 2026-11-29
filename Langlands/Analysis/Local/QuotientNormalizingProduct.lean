import Langlands.Analysis.Local.QuotientNormalizingFunction

/-! # A product measure comparison with a quotient normalizing function -/

noncomputable section

namespace Langlands.QuotientIntegration

open Function MeasureTheory MeasureTheory.Measure Set Topology
open scoped ENNReal

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
  {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
  [LocallyCompactSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {S : Subgroup G} [MeasurableSpace S] [BorelSpace S]
  {T : Subgroup H} [MeasurableSpace T] [BorelSpace T]
  [MeasurableSpace (LeftQuotient T)] [BorelSpace (LeftQuotient T)]
  {μG : Measure G} [SFinite μG] [μG.IsMulLeftInvariant] [μG.IsInvInvariant]
  {μH : Measure H} [IsFiniteMeasureOnCompacts μH]
  {μS : Measure S} {μT : Measure T} [μT.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μT]
  {ν : Measure (LeftQuotient T)}

/-- The change of variables `(g,h) ↦ (g⁻¹ j(h), T h)` sends the product of the
ambient measure weighted by the normalizing function and the slice measure to the
ambient measure times the compatible slice quotient measure. -/
theorem map_normalizing_prod_leftQuotient (j : H →* G) (hj : Continuous j)
    (hT : IsClosed (T : Set H)) (hν : IsCompatible T μH μT ν)
    (hMeasure : μS.map Subtype.val = μT.map (fun t : T => j t.val))
    {ρ : G → ℝ≥0∞} (hρ : IsNormalizingFunction S μS ρ) :
    Measure.map (fun z : G × H => (z.1⁻¹ * j z.2, leftQuotientMap T z.2))
      ((μG.withDensity ρ).prod μH) = μG.prod ν := by
  let : ν.Regular := hν.regular
  let : LocallyCompactSpace (LeftQuotient T) := leftQuotient_locallyCompactSpace T
  let : SecondCountableTopology (LeftQuotient T) :=
    (leftQuotient_isOpenQuotientMap T).secondCountableTopology
  let q := leftQuotientMap T
  have hq : Measurable q := continuous_quotient_mk'.measurable
  let φ : G × H → G × LeftQuotient T := fun z => (z.1⁻¹ * j z.2, q z.2)
  have hφ : Measurable φ :=
    (continuous_fst.inv.mul (hj.comp continuous_snd)).measurable.prodMk (hq.comp measurable_snd)
  apply Measure.ext_of_lintegral
  intro f hf
  have hM₁ : Measurable (fun z : G × H => ρ z.1 * f (φ z)) :=
    (hρ.measurable.comp measurable_fst).mul (hf.comp hφ)
  let F : G × H → ℝ≥0∞ := fun z => ρ (j z.2 * z.1⁻¹) * f (z.1, q z.2)
  have hM₂ : Measurable F :=
    (hρ.measurable.comp ((hj.comp continuous_snd).mul continuous_fst.inv).measurable).mul
      (hf.comp (measurable_fst.prodMk (hq.comp measurable_snd)))
  have hnorm (w : G) : ∫⁻ t : T, ρ (j t.val * w) ∂μT = 1 := by
    have hm : Measurable (fun g : G => ρ (g * w)) := hρ.measurable.comp (measurable_mul_const w)
    calc
      _ = ∫⁻ g, ρ (g * w) ∂(μT.map fun t : T => j t.val) :=
        (lintegral_map hm (hj.comp continuous_subtype_val).measurable).symm
      _ = ∫⁻ g, ρ (g * w) ∂(μS.map Subtype.val) := by rw [hMeasure]
      _ = 1 := by
        rw [lintegral_map hm continuous_subtype_val.measurable, hρ.lintegral_eq_one]
  have hinner (k : G) : ∫⁻ h, F (k, h) ∂μH = ∫⁻ x, f (k, x) ∂ν := by
    have hFk : Measurable (fun h => F (k, h)) :=
      hM₂.comp (measurable_const.prodMk measurable_id)
    rw [hν.lintegral_eq_lintegral_quotientAverageENNReal hT _ hFk]
    apply lintegral_congr
    intro x
    induction x using Quotient.inductionOn with
    | h h =>
      rw [quotientAverageENNReal_mk]
      change (∫⁻ t : T, ρ (j (t.val * h) * k⁻¹) * f (k, q (t.val * h)) ∂μT) = f (k, q h)
      simp only [q, leftQuotientMap_subgroup_mul, map_mul, mul_assoc]
      have hm : Measurable (fun t : T => ρ (j t.val * (j h * k⁻¹))) :=
        hρ.measurable.comp ((hj.comp continuous_subtype_val).mul continuous_const).measurable
      rw [lintegral_mul_const _ hm, hnorm, one_mul]
  rw [lintegral_map hf hφ]
  calc
    _ = ∫⁻ g, ∫⁻ h, f (φ (g, h)) ∂μH ∂μG.withDensity ρ :=
      lintegral_prod _ (hf.comp hφ).aemeasurable
    _ = ∫⁻ g, ∫⁻ h, ρ g * f (φ (g, h)) ∂μH ∂μG := by
      have hm : Measurable (fun g => ∫⁻ h, f (φ (g, h)) ∂μH) :=
        (hf.comp hφ).lintegral_prod_right'
      rw [lintegral_withDensity_eq_lintegral_mul _ hρ.measurable hm]
      refine lintegral_congr fun g => ?_
      exact (lintegral_const_mul _ ((hf.comp hφ).comp
        (measurable_const.prodMk measurable_id))).symm
    _ = ∫⁻ h, ∫⁻ g, ρ g * f (φ (g, h)) ∂μG ∂μH := lintegral_lintegral_swap hM₁.aemeasurable
    _ = ∫⁻ h, ∫⁻ k, F (k, h) ∂μG ∂μH := by
      refine lintegral_congr fun h => ?_
      let a : G → ℝ≥0∞ := fun g => ρ g * f (φ (g, h))
      change (∫⁻ g, a g ∂μG) = _
      rw [← lintegral_mul_left_eq_self a (j h),
        ← lintegral_inv_eq_self (μ := μG) (fun g => a (j h * g))]
      refine lintegral_congr fun k => ?_
      have he : (j h * k⁻¹)⁻¹ * j h = k := by group
      simp only [a, F, φ, he]
    _ = ∫⁻ k, ∫⁻ h, F (k, h) ∂μH ∂μG := (lintegral_lintegral_swap hM₂.aemeasurable).symm
    _ = ∫⁻ k, ∫⁻ x, f (k, x) ∂ν ∂μG := lintegral_congr hinner
    _ = ∫⁻ p, f p ∂μG.prod ν := (lintegral_prod f hf.aemeasurable).symm

/-- The normalizing-density product comparison for groups at independent universes. -/
def NormalizingProductQuotientStatement : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    (H : Type v) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [LocallyCompactSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (S : Subgroup G) [MeasurableSpace S] [BorelSpace S]
    (T : Subgroup H) [MeasurableSpace T] [BorelSpace T]
    [MeasurableSpace (LeftQuotient T)] [BorelSpace (LeftQuotient T)]
    (μG : Measure G) [SFinite μG] [μG.IsMulLeftInvariant] [μG.IsInvInvariant]
    (μH : Measure H) [IsFiniteMeasureOnCompacts μH]
    (μS : Measure S) (μT : Measure T) [μT.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μT]
    (ν : Measure (LeftQuotient T)) (j : H →* G), Continuous j →
    IsClosed (T : Set H) → IsCompatible T μH μT ν →
    μS.map Subtype.val = μT.map (fun t : T => j t.val) →
    ∀ ρ : G → ℝ≥0∞, IsNormalizingFunction S μS ρ →
      Measure.map (fun z : G × H => (z.1⁻¹ * j z.2, leftQuotientMap T z.2))
        ((μG.withDensity ρ).prod μH) = μG.prod ν

theorem normalizingProductQuotient : NormalizingProductQuotientStatement.{u, v} := by
  intro G _ _ _ _ _ H _ _ _ _ _ _ _ _ S _ _ T _ _ _ _ μG _ _ _ μH _ μS μT _ _ ν j hj hT hν hm ρ hρ
  exact map_normalizing_prod_leftQuotient j hj hT hν hm hρ

end Langlands.QuotientIntegration

import Langlands.Analysis.Local.QuotientInStages
import Langlands.Analysis.Local.VectorFiltrationHaarModulusProof

/-! # Weil integration in stages with a finite intermediate quotient measure -/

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

/-- For `Z ≤ H ≤ G` closed, a left `H`-invariant function integrates over `Z \ G`
as its integral over `H \ G` times the total intermediate quotient measure.
The Haar measure on `Z`, read as a subgroup of `H`, is the same in both Weil formulas. -/
theorem IsCompatible.integral_descend_stages_of_haar
    (hZ : IsClosed (Z : Set G)) (hH : IsClosed (H : Set G)) (hZH : Z ≤ H)
    (hμZ : Measure.map (HaarModulus.VectorFiltration.subgroupOfContinuousMulEquiv hZH) μZH = μZ)
    (hνZ : IsCompatible Z μG μZ νZ) (hνH : IsCompatible H μG μH νH)
    (hνZH : IsCompatible (Z.subgroupOf H) μH μZH νZH) (hfin : νZH Set.univ ≠ ⊤)
    (F : G → ℂ) (hFm : Measurable F) (hF : ∀ h : H, ∀ g : G, F (h.val * g) = F g) :
    ∫ q, descend Z F (descend_invariant_of_le hZH hF) q ∂νZ =
      ((νZH Set.univ).toReal : ℂ) * ∫ q, descend H F hF q ∂νH := by
  have : LocallyCompactSpace H := hH.locallyCompactSpace
  have : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology (H : Set G)
  have hZHc : IsClosed (Z.subgroupOf H : Set H) := hZ.preimage continuous_subtype_val
  obtain ⟨ρ₀, -, hρ, -⟩ := exists_continuous_isNormalizingFunction Z hZ μZ
  let ρ : G → ℝ≥0∞ := fun g => ρ₀ g
  have hρm : Measurable ρ := hρ.measurable
  let e := HaarModulus.VectorFiltration.subgroupOfContinuousMulEquiv hZH
  have hmass (g : G) : ∫⁻ h : H, ρ (h.val * g) ∂μH = νZH Set.univ := by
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
        hρm.comp (continuous_subtype_val.mul_const (x.val * g)).measurable
      have he : Measurable (⇑e) := e.continuous.measurable
      rw [lintegral_map hm' he]
      simp only [Subgroup.coe_mul, mul_assoc]
      rfl
  have hzero : νZH Set.univ ≠ 0 := Measure.measure_univ_ne_zero.mpr hνZH.nonzero
  have hρH : IsNormalizingFunction H μH (fun g => ρ g / νZH Set.univ) := by
    refine ⟨hρm.div_const _, fun g => ?_⟩
    have hm : Measurable fun h : H => ρ (h.val * g) :=
      hρm.comp (continuous_subtype_val.mul_const g).measurable
    simp_rw [div_eq_mul_inv]
    rw [lintegral_mul_const _ hm, hmass g, ENNReal.mul_inv_cancel hzero hfin]
  rw [hνZ.integral_descend_eq hZ hρ F hFm, hνH.integral_descend_eq hH hρH F hFm hF]
  simp_rw [ENNReal.toReal_div, div_eq_mul_inv, mul_comm _ (νZH Set.univ).toReal⁻¹,
    ← smul_smul]
  rw [integral_smul, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (ENNReal.toReal_ne_zero.mpr ⟨hzero, hfin⟩), Complex.ofReal_one, one_mul]

end Langlands.QuotientIntegration

import Langlands.Analysis.Local.QuotientHaarInStages
import Langlands.Analysis.Local.CentralQuotientOrbitalMeasure
import Langlands.TraceFormula.TwistedOrbital

/-! # Orbital integrals computed on the full central quotient -/

noncomputable section

namespace Langlands.QuotientIntegration

open MeasureTheory MeasureTheory.Measure Langlands.TraceFormula Langlands.Induction

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (g : G)

set_option hygiene false in
local notation "Z" => Subgroup.center G
set_option hygiene false in
local notation "H" => twistedCentralizer (MonoidHom.id G) g
set_option hygiene false in
local notation "Q" => G ⧸ Z

variable [MeasurableSpace (LeftQuotient Z)] [BorelSpace (LeftQuotient Z)]
  [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
  [MeasurableSpace (LeftQuotient (Subgroup.subgroupOf Z H))]
  [BorelSpace (LeftQuotient (Subgroup.subgroupOf Z H))]
  [MeasurableSpace Q] [BorelSpace Q]
  {μ : Measure G} [IsFiniteMeasureOnCompacts μ]
  {η : Measure Z} [η.IsMulRightInvariant] [IsFiniteMeasureOnCompacts η] [η.IsOpenPosMeasure]
  {ξ : Measure H} [ξ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts ξ]
  {ζ : Measure (Subgroup.subgroupOf Z H)} [ζ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts ζ]
  {νZ : Measure (LeftQuotient Z)} {νH : Measure (LeftQuotient H)}
  {νZH : Measure (LeftQuotient (Subgroup.subgroupOf Z H))}

/-- The integral of a conjugacy orbit function over the center quotient is the ordinary
orbital integral times the volume of the center quotient of the centralizer. -/
theorem integral_centerQuotient_eq_mass_mul_orbitalIntegral
    (hZH : Z ≤ H) (hη : Measure.map (HaarModulus.VectorFiltration.subgroupOfContinuousMulEquiv hZH) ζ = η)
    (hνZ : IsCompatible Z μ η νZ) (hνH : IsCompatible H μ ξ νH)
    (hνZH : IsCompatible (Subgroup.subgroupOf Z H) ξ ζ νZH) (hfin : νZH Set.univ ≠ ⊤)
    [(Measure.map (quotientInversion Z) νZ).IsInvInvariant]
    (f : G → ℂ) (hf : Measurable f) (b : Q → ℂ)
    (hb : ∀ t : G, b (QuotientGroup.mk t) = f (t⁻¹ * g * t)) :
    ∫ q, b q ∂Measure.map (quotientInversion Z) νZ =
      ((νZH Set.univ).toReal : ℂ) * orbitalIntegral g νH f := by
  let F : G → ℂ := fun t => f (t⁻¹ * g * t)
  have hF : Measurable F := hf.comp ((continuous_inv.mul continuous_const).mul continuous_id).measurable
  have hleft (h : H) (t : G) : F (h.val * t) = F t := by
    have he : h.val⁻¹ * g * h.val = g := by
      simpa only [mem_twistedCentralizer, MonoidHom.id_apply] using h.property
    change f ((h.val * t)⁻¹ * g * (h.val * t)) = f (t⁻¹ * g * t)
    rw [show (h.val * t)⁻¹ * g * (h.val * t) = t⁻¹ * (h.val⁻¹ * g * h.val) * t by group, he]
  have hclosed : IsClosed (Z : Set G) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  have hH : IsClosed (H : Set G) := by
    have he : (H : Set G) = {t : G | t⁻¹ * g * t = g} := by
      ext t
      simp only [SetLike.mem_coe, mem_twistedCentralizer, MonoidHom.id_apply, Set.mem_ofPred_eq]
    rw [he]
    exact isClosed_eq ((continuous_inv.mul continuous_const).mul continuous_id) continuous_const
  have hdesc : descend H F hleft = twistedOrbitFunction (MonoidHom.id G) g f := by
    funext q
    induction q using Quotient.inductionOn with
    | h t => simp only [descend_mk, twistedOrbitFunction_mk, MonoidHom.id_apply, F]
  rw [← integral_descend_eq_integral_map_quotientInversion F
    (descend_invariant_of_le hZH hleft) b hb,
    hνZ.integral_descend_stages_of_haar hclosed hH hZH
      hη hνH hνZH hfin F hF hleft, hdesc]
  rfl

end Langlands.QuotientIntegration

import Langlands.Analysis.Local.QuotientMass
import Langlands.Group.LeftQuotientInversion

/-! # Haar measure and integration on the quotient by a central subgroup -/

noncomputable section

namespace Langlands.QuotientIntegration

open MeasureTheory MeasureTheory.Measure Langlands.Induction

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {Z : Subgroup G} [Z.Normal]
  [MeasurableSpace Z] [BorelSpace Z]
  [MeasurableSpace (LeftQuotient Z)] [BorelSpace (LeftQuotient Z)]
  [MeasurableSpace (G ⧸ Z)] [BorelSpace (G ⧸ Z)]
  {μ : Measure G} {η : Measure Z} [η.IsMulRightInvariant]
  {ν : Measure (LeftQuotient Z)}

omit [BorelSpace G] in
/-- Inversion carries a compatible quotient measure to left Haar measure on the quotient group. -/
theorem IsCompatible.isHaarMeasure_map_quotientInversion (hν : IsCompatible Z μ η ν) :
    (Measure.map (quotientInversion Z) ν).IsHaarMeasure := by
  let e := quotientInversion Z
  let : ν.Regular := hν.regular
  let : ν.IsOpenPosMeasure := hν.isOpenPosMeasure
  let : (Measure.map e ν).Regular := Measure.Regular.map e
  refine
    { toIsFiniteMeasureOnCompacts := inferInstanceAs
        (IsFiniteMeasureOnCompacts (Measure.map e ν))
      toIsOpenPosMeasure := e.continuous.isOpenPosMeasure_map e.surjective
      toIsMulLeftInvariant := ⟨fun q => ?_⟩ }
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  have he : Measurable (⇑e) := e.continuous.measurable
  have hshift : (fun q' : G ⧸ Z => QuotientGroup.mk x * q') ∘ e =
      e ∘ rightTranslate Z x⁻¹ := by
    funext y
    induction y using Quotient.inductionOn with
    | h y =>
      change QuotientGroup.mk x * QuotientGroup.mk y⁻¹ = QuotientGroup.mk (y * x⁻¹)⁻¹
      rw [mul_inv_rev, inv_inv, QuotientGroup.mk_mul]
  rw [Measure.map_map (measurable_const_mul _) he, hshift,
    ← Measure.map_map he (rightTranslate Z x⁻¹).continuous.measurable,
    (hν.right_invariant x⁻¹).map_eq]

omit [MeasurableSpace G] [BorelSpace G] [MeasurableSpace Z] [BorelSpace Z]
  [η.IsMulRightInvariant] in
/-- If the quotient measure is inversion invariant, a descended integrand on the left
cosets and its version on the quotient group have equal integrals. -/
theorem integral_descend_eq_integral_map_quotientInversion
    [(Measure.map (quotientInversion Z) ν).IsInvInvariant]
    (F : G → ℂ) (hF : ∀ z : Z, ∀ g, F (z.val * g) = F g)
    (f : G ⧸ Z → ℂ) (hf : ∀ g : G, f (QuotientGroup.mk g) = F g) :
    ∫ q, descend Z F hF q ∂ν = ∫ q, f q ∂Measure.map (quotientInversion Z) ν := by
  let e := quotientInversion Z
  calc
    (∫ q, descend Z F hF q ∂ν) = ∫ q, f ((e q)⁻¹) ∂ν := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
      induction q using Quotient.inductionOn with
      | h g =>
        change F g = f (QuotientGroup.mk g⁻¹)⁻¹
        rw [← QuotientGroup.mk_inv, inv_inv, hf]
    _ = ∫ q, f q⁻¹ ∂Measure.map e ν :=
      (integral_map_equiv e.toMeasurableEquiv (fun q => f q⁻¹)).symm
    _ = _ := integral_inv_eq_self f (Measure.map e ν)

end Langlands.QuotientIntegration

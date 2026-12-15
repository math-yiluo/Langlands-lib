import Langlands.Endoscopy.SplitMeasureStatement
import Langlands.Analysis.Local.QuotientCompatibleScaling

/-! # Transport of compatible measures through the split quotient chart -/

noncomputable section
open MeasureTheory Topology
namespace Langlands.Endoscopy.splitTwist
open TraceFormula QuotientIntegration

/-- The inverse split chart transports the ordinary quotient measure times Haar
measure to the compatible twisted quotient measure. -/
theorem splitMeasure : SplitMeasureStatement := by
  intro G _ _ _ _ _ _ _ _ H _ _ _ _ _ _ _ _ τ δ C Z
    _ _ _ _ _ _ _ _ μ _ η _ μC _ _ μZ _ _ νC νZ hτ he hνC hνZ
  let T := ambientChart τ δ
  let Θ := quotientChart τ δ
  let e := centralizerContinuousEquiv τ.toMulEquiv τ.symm.continuous δ
  have hC : IsClosed (C : Set (G × H)) :=
    isClosed_eq ((continuous_inv.mul continuous_const).mul
      (splitTwist.continuous τ.toMulEquiv τ.continuous τ.symm.continuous)) continuous_const
  have hZ : IsClosed (Z : Set G) :=
    isClosed_eq ((continuous_inv.mul continuous_const).mul continuous_id) continuous_const
  let := leftQuotient_t2Space C hC
  let := leftQuotient_t2Space Z hZ
  let := leftQuotient_locallyCompactSpace C
  let := leftQuotient_locallyCompactSpace Z
  let := (leftQuotient_isOpenQuotientMap Z).secondCountableTopology
  let : νC.Regular := hνC.regular
  let : νZ.Regular := hνZ.regular
  let : (νZ.prod μ).Regular := inferInstance
  let : (Measure.map Θ.symm (νZ.prod μ)).Regular := Measure.Regular.map Θ.symm
  refine ⟨Θ.symm.continuous.measurable, ?_⟩
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro φ
  obtain ⟨f, hf, -⟩ := exists_positiveLifting_of_isMulRightInvariant C hC μC φ
  have hlift (q : LeftQuotient C) : quotientAverageReal C μC f q = φ q :=
    Quotient.inductionOn q hf
  -- In the ambient chart, left multiplication by C fixes the free coordinate.
  have havg (q : LeftQuotient Z) (a : G) :
      φ (Θ.symm (q, a)) = quotientAverageReal Z μZ (fun y => f (T.symm (y, a))) q := by
    obtain ⟨y, rfl⟩ := (leftQuotient_isOpenQuotientMap Z).surjective q
    let x := T.symm (y, a)
    have hx : T x = (y, a) := T.apply_symm_apply _
    have hq : Θ (leftQuotientMap C x) = (leftQuotientMap Z y, a) := by
      change (leftQuotientMap Z (T x).1, (T x).2) = _
      rw [hx]
    rw [← hq, Homeomorph.symm_apply_apply, ← hlift]
    change (∫ c : C, f (c.val * x) ∂μC) = ∫ z : Z, f (T.symm (z.val * y, a)) ∂μZ
    have hc (c : C) : c.val * x = T.symm ((e c).val * y, a) := by
      apply T.injective
      rw [Homeomorph.apply_symm_apply, show T (c.val * x) =
        ((e c).val * (T x).1, (T x).2) from ambientChart_mul τ δ c x, hx]
    simp_rw [hc]
    exact he.integral_comp e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun z : Z => f (T.symm (z.val * y, a)))
  have hslice (a : G) : HasCompactSupport (fun y : G => f (T.symm (y, a))) := by
    have hi : IsClosedEmbedding (fun y : G => (y, a)) :=
      ⟨isEmbedding_prodMkLeft a, by
        rw [show Set.range (fun y : G => (y, a)) = Prod.snd ⁻¹' {a} by
          ext ⟨y, z⟩
          simp [eq_comm]]
        exact isClosed_singleton.preimage continuous_snd⟩
    exact f.hasCompactSupport.comp_isClosedEmbedding (T.symm.isClosedEmbedding.comp hi)
  have hint : Integrable (fun p : G × G => f (T.symm p)) (μ.prod μ) :=
    (f.continuous.comp T.symm.continuous).integrable_of_hasCompactSupport
      (f.hasCompactSupport.comp_homeomorph T.symm)
  have hT := measurePreserving_ambientChart τ δ hτ
  calc
    (∫ q, φ q ∂Measure.map Θ.symm (νZ.prod μ)) = ∫ p, φ (Θ.symm p) ∂νZ.prod μ :=
      integral_map_equiv Θ.symm.toMeasurableEquiv φ
    _ = ∫ a, ∫ q, φ (Θ.symm (q, a)) ∂νZ ∂μ :=
      integral_prod_symm _ ((φ.continuous.comp Θ.symm.continuous).integrable_of_hasCompactSupport
        (φ.hasCompactSupport.comp_homeomorph Θ.symm))
    _ = ∫ a, ∫ y, f (T.symm (y, a)) ∂μ ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun a => by
        simp_rw [havg]
        exact hνZ.integral_quotientAverageReal _ (by fun_prop) (hslice a)
    _ = ∫ p, f (T.symm p) ∂μ.prod μ := (integral_prod_symm _ hint).symm
    _ = ∫ x, f x ∂μ.prod η := (hT.symm T.toMeasurableEquiv).integral_comp
      T.symm.toMeasurableEquiv.measurableEmbedding f
    _ = ∫ q, quotientAverageReal C μC f q ∂νC :=
      (hνC.integral_quotientAverageReal f f.continuous f.hasCompactSupport).symm
    _ = ∫ q, φ q ∂νC := by simp_rw [hlift]

end Langlands.Endoscopy.splitTwist

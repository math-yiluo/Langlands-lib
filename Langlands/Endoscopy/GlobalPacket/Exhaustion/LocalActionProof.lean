import Langlands.Endoscopy.GlobalPacket.Exhaustion.LocalAction

/-! # A bounded coefficient for strong integrals with common finite-dimensional image -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory InnerProductSpace Langlands.Analysis Langlands.Analysis.OperatorIdeals
open scoped InnerProductSpace BoundedContinuousFunction

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
universe w

theorem localAction : LocalActionStatement.{w} := by
  intro G _ _ _ _ _ R m
  have hi (f : G → ℂ) (h : Integrable f m) : Integrates m R.ρ f (R.act m f) := by
    rw [LocalAction.act, dite_eq_left h]
    exact fun y => ⟨isometricActionIntegrand_integrable m R.ρ R.norm
      (fun x => (R.continuous x).aestronglyMeasurable) f h y, rfl⟩
  refine ⟨hi, ?_⟩
  intro U hU
  let b := stdOrthonormalBasis ℂ U
  let v (i : Fin (Module.finrank ℂ U)) : R.H := b i
  let c (i : Fin (Module.finrank ℂ U)) (g : G) := ⟪v i, R.ρ g (v i)⟫_ℂ
  have hc : Continuous (fun g => ∑ i, c i g) := continuous_finsetSum _
    (fun i _ => continuous_const.inner (R.continuous (v i)))
  have hb (g : G) : ‖∑ i, c i g‖ ≤ ∑ i : Fin (Module.finrank ℂ U), ‖v i‖ * ‖v i‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact (norm_inner_le_norm _ _).trans (by rw [R.norm])
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ hc _ hb, ?_⟩
  intro f hf h
  let p := (R.act m f).codRestrict U h
  have he : R.act m f = U.subtypeL.comp p := by ext; rfl
  have hint (i) : Integrable (fun g => f g * c i g) m := by
    simpa only [innerSL_apply_apply, inner_smul_right, c] using
      (innerSL ℂ (v i)).integrable_comp (hi f hf (v i)).1
  change operatorTrace (R.act m f) = ∫ g, f g * ∑ i, c i g ∂m
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => hint i), he,
    (operatorTrace_finite_compression U.subtypeL p).2, operatorTrace_eq_sum_diagonal b]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ⟪v i, R.act m f (v i)⟫_ℂ = _
  rw [(hi f hf (v i)).2]
  simpa only [innerSL_apply_apply, inner_smul_right, c] using
    ((innerSL ℂ (v i)).integral_comp_comm (hi f hf (v i)).1).symm

end Langlands.Endoscopy.GlobalPacket.Exhaustion

import Langlands.Endoscopy.TateRecoveryStatement
import Langlands.Group.GL.LocalFieldTopology
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalMinimalModulusDeterminant
import Langlands.HarmonicAnalysis.UnitConjugation.UnitHaarDensity
import Mathlib.Topology.Algebra.IsOpenUnits

/-! # Multiplicative Haar measure for Tate integrals -/

open MeasureTheory
open scoped ENNReal
open Langlands.HarmonicAnalysis

namespace Langlands.Endoscopy.TateRecovery

universe u

/-- The density `1 / |x|` cancels the additive Haar modulus of multiplication by `x`. -/
theorem multiplicativeHaar (F : Type u) [Field F] [TopologicalSpace F]
    [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [MeasurableSpace F] [BorelSpace F] [MeasurableSpace Fˣ] [BorelSpace Fˣ]
    (μ : AdditiveHaarMeasure F) : MultiplicativeHaarStatement F μ := by
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.secondCountableTopology F
  have := LocalFieldTopology.units_totallyDisconnectedSpace F
  obtain ⟨w, _, hw, hHaar⟩ := UnitConjugation.unitHaarDensity
    (IsOpenUnits.isOpenEmbedding_unitsVal (M := F)) μ.measure
  have hweight : (fun x : Fˣ => ENNReal.ofReal (LocalField.residueNormalizedAbsoluteValue F x)⁻¹) =
      (fun x : Fˣ => (w x : ℝ≥0∞)) := by
    funext x
    rw [ENNReal.ofReal_inv_of_pos ((LocalField.residueNormalizedAbsoluteValue F).pos x.ne_zero),
      ← HarishChandraSchwartz.distribHaarChar_eq_residueNormalizedAbsoluteValue F x,
      ENNReal.ofReal_coe_nnreal, hw]
  unfold MultiplicativeHaarStatement multiplicativeMeasure
  rw [hweight]
  exact hHaar

end Langlands.Endoscopy.TateRecovery

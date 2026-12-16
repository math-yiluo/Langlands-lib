import Langlands.Covering.KazhdanPatterson.KPArchComplexPowerMatch
import Langlands.Analysis.CompactLinearParameterIntegralProof

/-! # Matrix smoothness for the convolution powers of radial tests -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.KazhdanPatterson.KPArchRadial
open Langlands.Analysis
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open scoped Classical Matrix.Norms.Operator CompactlySupported ContDiff

variable {r n : ℕ}
local notation "G" => Langlands.GeneralLinear r ℂ
local notation "M" => Matrix (Fin r) (Fin r) ℂ

/-- A test that extends smoothly to the full complex matrix space. -/
def SmoothRestriction (f : G → ℂ) : Prop :=
  ∃ F : M → ℂ, ContDiff ℝ ∞ F ∧ ∀ g : G, f g = F g.val

section

private instance : SecondCountableTopology G :=
  Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology

variable [MeasurableSpace (Langlands.GeneralLinear r ℂ)] [BorelSpace (Langlands.GeneralLinear r ℂ)]
  (μ : Measure (Langlands.GeneralLinear r ℂ)) [IsFiniteMeasureOnCompacts μ]

theorem SmoothRestriction.powers {f : C_c(G, ℂ)} (hf : SmoothRestriction f) (j : ℕ) :
    SmoothRestriction (compactlySupportedMulConvolutionPowers μ f j) := by
  induction j with
  | zero => exact hf
  | succ j ih =>
    obtain ⟨F, hF, hres⟩ := ih
    let A : G → M →L[ℝ] M := fun y => ContinuousLinearMap.mul ℝ M (y⁻¹).val
    have hA : Continuous A := (ContinuousLinearMap.mul ℝ M).continuous.comp
      (Units.continuous_val.comp continuous_inv)
    have hd := (Langlands.Analysis.compactLinearParameterIntegral G M M μ (tsupport f)
      f.hasCompactSupport.isCompact Set.univ isOpen_univ Set.univ isOpen_univ f f.continuous
      A hA F hF.contDiffOn (fun _ _ _ _ => Set.mem_univ _)).1
    refine ⟨_, contDiffOn_univ.mp hd, fun g => ?_⟩
    rw [compactlySupportedMulConvolutionPowers, compactlySupportedMulConvolution_apply,
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    · apply integral_congr_ae
      filter_upwards with y
      rw [hres]
      rfl
    · intro y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]

end

theorem smoothRestriction_radialSource (hn : 0 < n) (R : ℝ) :
    SmoothRestriction (radialSource r hn R) :=
  ⟨_, contDiff_weightedRadialCutoff r hn R, fun _ => rfl⟩

theorem smoothRestriction_radialTarget (R : ℝ) :
    SmoothRestriction (radialTarget r R) :=
  ⟨_, contDiff_radialCutoff r one_pos R, fun _ => rfl⟩

end Langlands.KazhdanPatterson.KPArchRadial

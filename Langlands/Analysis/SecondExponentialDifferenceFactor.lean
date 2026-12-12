import Langlands.Analysis.CompactContinuousMapPostcomposition
import Langlands.Analysis.CompactIntervalPrimitive
import Langlands.Analysis.ExponentialDifferenceFactor

noncomputable section

open Function MeasureTheory NormedSpace Set
open scoped ContDiff Interval

namespace Langlands.Analysis

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

local notation "J" => Icc (0 : ℝ) 1

private local instance : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩

private def unitIntervalSmulFamily : A →L[ℝ] C(J, A) :=
  LinearMap.mkContinuous
    { toFun := fun X => ⟨fun t => (t : ℝ) • X, continuous_subtype_val.smul continuous_const⟩
      map_add' := fun X Y => ContinuousMap.ext fun t => smul_add (t : ℝ) X Y
      map_smul' := fun s X => ContinuousMap.ext fun t => smul_comm (t : ℝ) s X }
    1 (fun X => by
      apply (ContinuousMap.norm_le _ (by positivity)).mpr
      intro t
      change ‖(t : ℝ) • X‖ ≤ 1 * ‖X‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg t.property.1]
      exact mul_le_mul_of_nonneg_right t.property.2 (norm_nonneg X))

private theorem contDiff_intervalIntegral_smulFamily {f : A → A} (hf : ContDiff ℝ ∞ f)
    {w : ℝ → ℝ} (hw : Continuous w) :
    ContDiff ℝ ∞ (fun X : A => ∫ t : ℝ in (0 : ℝ)..1, w t • f (t • X)) := by
  let F (u : C(J, A)) := (⟨f, hf.continuous⟩ : C(A, A)).comp u
  have hF : ContDiff ℝ ∞ F := contDiff_continuousMap_postcomp hf
  let W : C(J, A →L[ℝ] A) :=
    ⟨fun t => ContinuousLinearMap.lsmul ℝ ℝ (w (t : ℝ)),
      (ContinuousLinearMap.lsmul ℝ ℝ).continuous.comp (hw.comp continuous_subtype_val)⟩
  let L : C(J, A) →L[ℝ] A :=
    (ContinuousMap.evalCLM (R := ℝ) (⟨1, zero_le_one, le_rfl⟩ : J)).comp
      (compactIntervalPrimitiveCLM (⟨0, le_rfl, zero_le_one⟩ : J))
  have hs : ContDiff ℝ ∞ (fun X : A => L (continuousMapPointwiseApply W (F (unitIntervalSmulFamily X)))) :=
    L.contDiff.comp ((continuousMapPointwiseApply W).contDiff.comp
      (hF.comp (unitIntervalSmulFamily (A := A)).contDiff))
  convert hs using 1
  funext X
  symm
  change (∫ t in (0 : ℝ)..1, ContinuousMap.IccExtendCM
    (continuousMapPointwiseApply W (F (unitIntervalSmulFamily X))) t) = _
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  rw [ContinuousMap.IccExtendCM_of_mem ht]
  rfl

/-- The first integral factor of the exponential is globally smooth. -/
theorem contDiff_expDifferenceFactor : ContDiff ℝ ∞ (expDifferenceFactor : A → A) := by
  have hexp : ContDiff ℝ ∞ (exp : A → A) :=
    contDiff_iff_contDiffAt.mpr fun X => (exp_analytic (𝕂 := ℝ) X).contDiffAt
  change ContDiff ℝ ∞ (fun X : A => ∫ t : ℝ in (0 : ℝ)..1, exp (t • X))
  simpa only [one_smul] using
    (contDiff_intervalIntegral_smulFamily hexp (continuous_const (y := (1 : ℝ))))

/-- A smooth factor of `expDifferenceFactor X - 1` at `X = 0`. -/
def secondExpDifferenceFactor (X : A) : A :=
  ∫ t : ℝ in (0 : ℝ)..1, t • expDifferenceFactor (t • X)

theorem contDiff_secondExpDifferenceFactor : ContDiff ℝ ∞ (secondExpDifferenceFactor : A → A) :=
  contDiff_intervalIntegral_smulFamily contDiff_expDifferenceFactor continuous_id

theorem expDifferenceFactor_sub_one (X : A) :
    expDifferenceFactor X - 1 = X * secondExpDifferenceFactor X := by
  let L := ContinuousLinearMap.mul ℝ A X
  have hE : Continuous (fun t : ℝ => exp (t • X)) :=
    (contDiff_iff_contDiffAt.mpr fun Y : A => (exp_analytic (𝕂 := ℝ) Y).contDiffAt
      : ContDiff ℝ ∞ (exp : A → A)).continuous.comp (continuous_id.smul continuous_const)
  have hC : Continuous (fun t : ℝ => t • expDifferenceFactor (t • X)) :=
    continuous_id.smul (continuous_expDifferenceFactor.comp (continuous_id.smul continuous_const))
  calc
    expDifferenceFactor X - 1 = ∫ t : ℝ in (0 : ℝ)..1, exp (t • X) - 1 := by
      rw [intervalIntegral.integral_sub (hE.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const, sub_zero, one_smul]
      rfl
    _ = ∫ t : ℝ in (0 : ℝ)..1, L (t • expDifferenceFactor (t • X)) := by
      apply intervalIntegral.integral_congr
      intro t _
      change exp (t • X) - 1 = L (t • expDifferenceFactor (t • X))
      rw [exp_sub_one_eq_mul_expDifferenceFactor]
      change (t • X) * expDifferenceFactor (t • X) = X * (t • expDifferenceFactor (t • X))
      rw [smul_mul_assoc, mul_smul_comm]
    _ = L (secondExpDifferenceFactor X) := L.intervalIntegral_comp_comm (hC.intervalIntegrable _ _)

theorem one_sub_expDifferenceFactor_mul_neg (X : A) :
    1 - expDifferenceFactor X * expDifferenceFactor (-X) =
      X * (secondExpDifferenceFactor (-X) - secondExpDifferenceFactor X * expDifferenceFactor (-X)) := by
  calc
    _ = -(expDifferenceFactor (-X) - 1) -
        (expDifferenceFactor X - 1) * expDifferenceFactor (-X) := by noncomm_ring
    _ = _ := by
      rw [expDifferenceFactor_sub_one, expDifferenceFactor_sub_one]
      noncomm_ring

end Langlands.Analysis

import Langlands.HarmonicAnalysis.HarishChandraSchwartz.Height
import Mathlib.Topology.LocallyConstant.Basic

/-! # A scalar-invariant height for parabolic matrix cutoffs -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open HarishChandraSchwartz Matrix
universe u v

variable {F : Type u} [NormedField F] {ι : Type v} [Fintype ι] [DecidableEq ι]

/-- The logarithm of the absolute determinant divided by the dimension. -/
def meanLogDet (X : GL ι F) : ℝ := Real.log ‖X.val.det‖ / (Fintype.card ι : ℝ)

/-- One-sided height with its scalar contribution removed. -/
def projectiveHeight [Nonempty ι] (X : GL ι F) : ℝ :=
  Real.log (entryNorm X.val) - meanLogDet X

/-- Determinant normalization keeps the cutoff locally constant and gives
control of both the forward and inverse matrices up to scalar. -/
def ProjectiveHeightStatement : Prop :=
  ∀ {F : Type u} [NormedField F] [IsUltrametricDist F]
    {ι : Type v} [Fintype ι] [DecidableEq ι] [Nonempty ι],
    IsLocallyConstant (meanLogDet : GL ι F → ℝ) ∧
    IsLocallyConstant (projectiveHeight : GL ι F → ℝ) ∧
    ∀ X : GL ι F, 0 < entryNorm X.val ∧
    meanLogDet X⁻¹ = -meanLogDet X ∧
    0 ≤ projectiveHeight X ∧ projectiveHeight X ≤ 2 * Real.log (glNorm X) ∧
    projectiveHeight X + projectiveHeight X⁻¹ ≤ (Fintype.card ι : ℝ) * projectiveHeight X ∧
    (glNorm X ≤ 1 → meanLogDet X = 0 ∧ projectiveHeight X = 0) ∧
    (∀ t : ℝ, projectiveHeight X ≤ t ↔ entryNorm X.val ≤ Real.exp (t + meanLogDet X)) ∧
    ∀ Y : GL ι F, meanLogDet (X * Y) = meanLogDet X + meanLogDet Y ∧
      projectiveHeight (X * Y) ≤ projectiveHeight X + projectiveHeight Y ∧
      (∀ r : F, Y.val = r • X.val →
        meanLogDet Y = Real.log ‖r‖ + meanLogDet X ∧ projectiveHeight Y = projectiveHeight X) ∧
      (glNorm Y ≤ 1 → projectiveHeight (Y * X) = projectiveHeight X ∧
        projectiveHeight (X * Y) = projectiveHeight X)

end Langlands.Endoscopy.LieTrace

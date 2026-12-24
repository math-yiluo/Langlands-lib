import Langlands.Stabilization.Local.WeightedReal.LogGerms
import Langlands.Stabilization.Local.Weighted.Expansions.RootExpansion
import Langlands.LinearAlgebra.GMFamilyLeviRootBasis

/-! # Real projected correction coefficients in the logarithmic algebra -/

noncomputable section

open Classical Langlands.GMFamily Langlands.Stabilization.Local.Weighted
open scoped RealInnerProductSpace

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal.LogGerms

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (R : Finset E) (a L K : Submodule ℝ E)

/-- Roots of the group with split space `K` in the common Euclidean realization. -/
def rootsAt := R.filter fun β => restrictedRoot K β = 0

/-- Pull a restricted root on `L` back to the initial split space by `H ↦ H_L`. -/
def pullRoot (α : L) : StrongDual ℝ a :=
  (innerSL ℝ α).comp (L.orthogonalProjectionOnto.comp a.subtypeL)

/-- Real absolute value of the difference of opposite root characters at `exp(H_L)`. -/
def realRootBase (t : L → {s : ℝ // s ≠ 0}) (H : regular R a) (α : L) : ℝ :=
  let x := (t α).val * pullRoot a L α H.val
  |Real.exp x - Real.exp (-x)|

/-- Regular chamber limit with the half spectral parameter of MW II.1.5. -/
def projectedCorrection (q : L → ℝ) (t : L → {s : ℝ // s ≠ 0}) (H : regular R a) : ℂ :=
  leviCorrection R L K (correctionFamily L (fun α => q α • α) (realRootBase R a L t H))

/-- Gram volume expression with both signs of each restricted root. -/
def projectedRootSum (q : L → ℝ) (t : L → {s : ℝ // s ≠ 0}) (H : regular R a) : ℂ :=
  let T := (restrictedRoots L (rootsAt R K)).erase 0
  ∑ B ∈ T.powersetCard (Module.finrank ℝ L - Module.finrank ℝ K),
    (gramVolume (fun α : B => (α : L)) : ℂ) *
      ∏ α ∈ B, ((q α * Real.log (realRootBase R a L t H α) / 2 : ℝ) : ℂ)

/-- The projected factors stay regular. The root sums belong to the logarithmic algebra
and give the actual chamber coefficients under MW II.3.2's volume expansion. -/
def ProjectedCorrectionStatement {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (R : Finset E) (a : Submodule ℝ E) : Prop :=
  IsRootSet R → IsLeviSpace R a →
  ∀ L ∈ leviSpaces R a, ∀ (q : L → ℝ) (t : L → {s : ℝ // s ≠ 0}),
    (∀ α ∈ (restrictedRoots L R).erase 0, pullRoot a L α ∈ projectedForms R a ∧
      ∀ H : regular R a, 0 < realRootBase R a L t H α) ∧
    projectedRootSum R a L L q t = 1 ∧
    ∀ K ∈ leviSpaces R a, K ≤ L →
      projectedRootSum R a L K q t ∈ logFunctions R a ∧
      (Expansions.RootExpansionStatement.{u} →
        projectedCorrection R a L K q t = projectedRootSum R a L K q t)

#check ProjectedCorrectionStatement

end Langlands.Stabilization.Local.WeightedReal.LogGerms

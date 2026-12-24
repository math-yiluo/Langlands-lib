import Langlands.Stabilization.Local.WeightedReal.GermRestriction
import Langlands.Stabilization.Local.WeightedReal.ProjectedCorrection
import Langlands.Stabilization.Local.WeightedReal.GermInversion

/-! # Restriction of the inverse logarithmic row to a Levi interval -/

noncomputable section

open Classical Langlands.GMFamily
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal.LogGerms

universe u v

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Only entries on the Levi interval occur in the triangular recursion. -/
def IsProjectedTable (R : Finset E) (a : Submodule ℝ E)
    (q : ∀ L : Submodule ℝ E, L → ℝ) (t : ∀ L : Submodule ℝ E, L → {s : ℝ // s ≠ 0})
    (r : Submodule ℝ E → Submodule ℝ E → logFunctions R a) : Prop :=
  ∀ L ∈ leviSpaces R a, ∀ J ∈ leviSpaces R a, J ≤ L →
    (r L J).val = projectedRootSum R a L J (q L) (t L)

/-- Compatibility of (4) and the signed lift of (5) in MW V.6.2.
`K` is the split space of the intermediate Levi, `T` its roots. -/
def LeviRowCompatibility (R T : Finset E) (a K : Submodule ℝ E)
    (r : Submodule ℝ E → Submodule ℝ E → logFunctions R a)
    (s : Submodule ℝ E → Submodule ℝ E → logFunctions T a) : Prop :=
  ∀ (H : regular R a) (Y : a), (Y - H.val).val ∈ K →
    ∃ hY : Y ∈ regular T a,
      (∀ J ∈ leviSpaces T a, (inverseRow T a s J).val ⟨Y, hY⟩ = (inverseRow R a r J).val H) ∧
      ∀ (D : Type v) [AddCommGroup D] [Module ℂ D] (d : D),
        evalLift T a D ⟨Y, hY⟩ (inverseLift T a s K d) =
          evalLift R a D H (inverseLift R a r K d)

/-- The subsystem for a Levi gives the whole interval above its split space.
Each table of projected sums restricts there with identical inverse coefficients. -/
def GermLeviStatement {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (R : Finset E) (a : Submodule ℝ E) : Prop :=
  IsRootSet R → IsLeviSpace R a →
  ∀ (q : ∀ L : Submodule ℝ E, L → ℝ) (t : ∀ L : Submodule ℝ E, L → {s : ℝ // s ≠ 0}),
    (∃ r, IsProjectedTable R a q t r) ∧
    ∀ K ∈ leviSpaces R a, let T := rootsAt R K
    IsRootSet T ∧ IsLeviSpace T a ∧ centralSpace T = K ∧
    leviSpaces T a = (leviSpaces R a).filter (K ≤ ·) ∧
    (∃ s, IsProjectedTable T a q t s) ∧
    ∀ r s, IsProjectedTable R a q t r → IsProjectedTable T a q t s →
      LeviRowCompatibility.{u,v} R T a K r s

end Langlands.Stabilization.Local.WeightedReal.LogGerms

import Langlands.Stabilization.Local.Weighted.CorrectionLimit
import Langlands.Stabilization.Local.Weighted.Expansions.BasisSum

/-! # Signed correction coefficients in integral character coordinates -/

open Classical Langlands.GMFamily Langlands.Endoscopy.Weighted
open Langlands.Endoscopy.Weighted.LogGerm

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u v

/-- With both root signs present, the inverse correction is the sum of the
inverse class sums weighted by the signed covolume divided by `2^n`. -/
def CoordinateExpansionStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (I : Type) [Fintype I]
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E), IsRootSet R → IsLeviSpace R a →
    ∀ (q : a → ℝ) (χ : a → I → ℤ) (e : (I → ℝ) →ₗ[ℝ] a),
      let X := fun β : I → ℤ => e (fun i => (β i : ℝ))
      let T := (restrictedRoots a R).erase 0
      let S := T.image χ
      let n := Module.finrank ℝ a - Module.finrank ℝ (centralSpace R)
      let b := fun B => (2 : ℝ)⁻¹ ^ n *
        basisWeight (fun β => innerₗ a (X β)) (fun β => q (X β) • X β) B
      (∀ α ∈ T, X (χ α) = α) → ∀ t : Torus F I,
        (-1 : ℂ) ^ n * familyZeroValue R a
          (correctionFamily a (fun α => q α • α) (perturbationBase a F χ t)) =
        ∑ J ∈ classes S n, inverseClassSum F S n J b t

end Langlands.Stabilization.Local.Weighted.Expansions

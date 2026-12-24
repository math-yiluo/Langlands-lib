import Langlands.Stabilization.Local.Weighted.CorrectionLimit

/-! # Products with root corrections over Levi spaces -/

noncomputable section

open Classical Langlands.GMFamily Langlands.Endoscopy.Weighted
open Langlands.Stabilization.Local.Weighted

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- Expansion of the product of a root correction and a second family, in the
ambient group and inside every face. -/
def CorrectionProductStatement
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E) (ρ : a → a) (b : a → ℝ)
    (v : Finset E → StrongDual ℝ a → ℂ) : Prop :=
  let r := correctionFamily a ρ b
  IsRootSet R → IsLeviSpace R a → IsFamily R a r → IsFamily R a v →
  familyZeroValue R a (familyMul a r v) =
    ∑ L ∈ leviSpaces R a,
      leviCorrection R a L r * familyZeroValue R L (inducedFamily R L a v) ∧
  ∀ Q ∈ faces R a,
    let U := leviRoots R Q
    let w := fun S => v (Q ∪ S)
    IsFamily U a r ∧
    familyZeroValue U a (fun S => familyMul a r v (Q ∪ S)) =
      ∑ L ∈ leviSpaces U a,
        leviCorrection U a L r * familyZeroValue U L (inducedFamily U L a w)

#check CorrectionProductStatement

end Langlands.Stabilization.Local.WeightedReal

import Langlands.Endoscopy.Generic.EvenPrincipal

/-! # A finite family of regular even orthogonal representatives -/

namespace Langlands.Endoscopy.Generic
open EvenOrthogonal MulAction
universe v

/-- Retain the given negative simple representative of its rational orbit. -/
def EvenRepresentativesStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (m : ℕ) (d : Fˣ) (X : lieSpace m d),
    IsNilpotent X.val → X.val ^ (2*m) ≠ 0 → EvenNegative.{v} m d X.val →
    letI := evenAdjoint m d
    ∃ (O : Type) (_ : Fintype O) (i₀ : O) (Z : O → lieSpace m d), Z i₀ = X ∧
      (∀ i, IsNilpotent (Z i).val ∧ (Z i).val ^ (2*m) ≠ 0 ∧ EvenNegative.{v} m d (Z i).val) ∧
      (∀ W : lieSpace m d, (IsNilpotent W.val ∧ W.val ^ (2*m) ≠ 0) ↔
        ∃! i, W ∈ orbit (evenPoints m d) (Z i))

end Langlands.Endoscopy.Generic

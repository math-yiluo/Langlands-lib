import Langlands.LocalField.IntegralMatrixReduction

/-! # Saturating the integral matrices under conjugation -/

open ValuativeRel
namespace Langlands.Endoscopy.Transfer.Exponential
open IntegralMatrixReduction
universe u

/-- Over a nonarchimedean local field the conjugacy saturation of the integral
matrices is clopen and is detected by the characteristic polynomial. -/
def IntegralConjugacyStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ),
    let S := {A : Matrix (Fin n) (Fin n) F | ∀ i : ℕ, valuation F (A.charpoly.coeff i) ≤ 1}
    IsClopen S ∧ ∀ A, A ∈ S ↔
      ∃ u : (Matrix (Fin n) (Fin n) F)ˣ, IsIntegralMatrix (u.val * A * (u⁻¹).val)

end Langlands.Endoscopy.Transfer.Exponential

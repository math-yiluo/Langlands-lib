import Langlands.LocalField.IntegralMatrixReduction

/-! # The full Levi of split GL₂ and the central lattice condition -/

namespace Langlands.Endoscopy.Weighted.CentralProjection

open IntegralMatrixReduction ValuativeRel

universe u

/-- With two a unit, discarding the scalar part can turn an entire orbit
missing the hyperspecial lattice into one meeting it on the hyperspecial subgroup. -/
def GLTwoObstructionStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] (π : F),
    valuation F (2 : F) = 1 → 0 < valuation F π → valuation F π < 1 →
    let D : Matrix (Fin 2) (Fin 2) F := !![1, 0; 0, -1]
    let Y := π⁻¹ • (1 : Matrix (Fin 2) (Fin 2) F) + D
    Y 0 0 ≠ Y 1 1 ∧ D 0 0 ≠ D 1 1 ∧ D.trace = 0 ∧
    Y - (Y.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) F) = D ∧
    1 < valuation F Y.trace ∧
    (∀ g : (Matrix (Fin 2) (Fin 2) F)ˣ, ¬ IsIntegralMatrix ((g⁻¹).val * Y * g.val)) ∧
    IsIntegralMatrix D ∧
    ∀ g : (Matrix (Fin 2) (Fin 2) F)ˣ, IsIntegralMatrix g.val → IsIntegralMatrix (g⁻¹).val →
      IsIntegralMatrix ((g⁻¹).val * D * g.val)

end Langlands.Endoscopy.Weighted.CentralProjection

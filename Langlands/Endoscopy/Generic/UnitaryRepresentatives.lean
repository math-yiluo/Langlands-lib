import Langlands.Endoscopy.Generic.UnitaryPrincipal

/-! # A finite family of regular unitary representatives -/

namespace Langlands.Endoscopy.Generic
open UnitaryRegular Tempered.TraceCartan QuasiSplitUnitary MulAction
open scoped _root_.Matrix

/-- Retain the given negative simple representative of its rational orbit. -/
def UnitaryRepresentativesStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (a : Fˣ) [Fact (¬ IsSquare (a : F))]
    (n : ℕ) (X : lieSpace a (n+1)),
    IsNilpotent X.val → X.val ^ n ≠ 0 →
    (∃ t : Fin n → Extension a, (∀ k, t k ≠ 0) ∧ X.val = (upper t)ᵀ) →
    letI : SMul (groupOf (conjugation a) (n+1)) (lieSpace a (n+1)) :=
      (unitaryAdjoint a (n+1)).toSMul
    ∃ (O : Type) (_ : Fintype O) (i₀ : O) (Z : O → lieSpace a (n+1)), Z i₀ = X ∧
      (∀ i, IsNilpotent (Z i).val ∧ (Z i).val ^ n ≠ 0 ∧
        ∃ t : Fin n → Extension a, (∀ k, t k ≠ 0) ∧ (Z i).val = (upper t)ᵀ) ∧
      (∀ W : lieSpace a (n+1), (IsNilpotent W.val ∧ W.val ^ n ≠ 0) ↔
        ∃! i, W ∈ orbit (groupOf (conjugation a) (n+1)) (Z i))

end Langlands.Endoscopy.Generic

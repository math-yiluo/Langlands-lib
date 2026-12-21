import Langlands.Endoscopy.Generic.UnitaryOrbit

/-! # Negative simple representatives for unitary nilpotents -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open UnitaryRegular Tempered.TraceCartan QuasiSplitUnitary
open scoped _root_.Matrix

/-- Every regular unitary nilpotent of positive size admits a negative
simple representative with every simple coefficient nonzero. -/
def UnitaryPrincipalStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (a : Fˣ) [Fact (¬ IsSquare (a : F))]
    (n : ℕ) (x : lieSpace a (n+1)), IsNilpotent x.val → x.val ^ n ≠ 0 →
    ∃ (g : groupOf (conjugation a) (n+1)) (t : Fin n → Extension a),
      (∀ i, t i ≠ 0) ∧ (g.val⁻¹).val * x.val * g.val.val = (upper t)ᵀ

end Langlands.Endoscopy.Generic

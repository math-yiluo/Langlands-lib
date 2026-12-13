import Nyll.ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.SemilinearNaturality

/-! # Valuation order and the compatibility condition in local reciprocity -/

namespace Langlands.ClassFieldTheory.Local.Artin

open ValuativeRel

variable {F F' : Type*} [Field F] [ValuativeRel F] [Field F'] [ValuativeRel F']

/-- The ring isomorphism preserves and reflects comparisons of the canonical valuations. -/
def PreservesValuationOrder (e : F ≃+* F') : Prop :=
  ∀ x y, valuation F' (e x) ≤ valuation F' (e y) ↔ valuation F x ≤ valuation F y

theorem PreservesValuationOrder.semilinear {e : F ≃+* F'} (h : PreservesValuationOrder e) :
    LocalClassFieldTheory.SemilinearValuationCompatible F F' e := by
  let _ : Algebra F F' := e.toRingHom.toAlgebra
  exact ⟨fun x y => (h x y).symm⟩

end Langlands.ClassFieldTheory.Local.Artin

import Langlands.Ngo.ToralDifferential

/-! # The basis of Weyl-invariant polynomial one-forms -/

set_option autoImplicit false
universe u v w z

namespace Langlands.Ngo

/-- The basic differentials are a basis over the invariant ring. -/
def ToralInvariantFormsStatement : Prop :=
  ∀ (k : Type u) [Field k] (ι : Type v) [Finite ι] (X : Type w) (Y : Type z)
    [AddCommGroup X] [AddCommGroup Y] [Module.Free ℤ X] [Module.Finite ℤ X]
    [Module.Free ℤ Y] [Module.Finite ℤ Y] (P : RootDatum ι X Y) [P.IsReduced] (b : P.Base),
    GoodCharacteristic k b → ∀ (F : ToralGenerators k P),
      ∃ d : Module.Basis (Fin (Module.finrank ℤ X)) (toralInvariants k P) (toralInvariantForms k P),
        ∀ i, (d i).val = F.differential i

end Langlands.Ngo

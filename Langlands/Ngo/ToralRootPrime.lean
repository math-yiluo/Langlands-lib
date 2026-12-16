import Langlands.Ngo.ToralQuotient
import Langlands.Ngo.GoodCharacteristic

set_option autoImplicit false
noncomputable section

universe u v w z t

namespace Langlands.Ngo

/-- The differentials of two roots are distinct prime factors up to opposition. -/
def ToralRootPrimeStatement : Prop :=
  ∀ (k : Type u) [Field k] (ι : Type v) [Finite ι] (X : Type w) (Y : Type z)
    [AddCommGroup X] [AddCommGroup Y] [Module.Free ℤ X] [Module.Finite ℤ X]
    [Module.Free ℤ Y] [Module.Finite ℤ Y] (P : RootDatum ι X Y) [P.IsReduced] (b : P.Base),
    GoodCharacteristic k b →
      (∀ i, Prime (toralLinear k (P.root i))) ∧
      (∀ i j, toralLinear k (P.root i) ∣ toralLinear k (P.root j) ↔
        i = j ∨ P.root i = -P.root j)

end Langlands.Ngo

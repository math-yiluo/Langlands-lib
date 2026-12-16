import Langlands.Ngo.ToralQuotient
import Langlands.Ngo.GoodCharacteristic

set_option autoImplicit false
noncomputable section

universe u v w z t

namespace Langlands.Ngo

/-- Each nonidentity fixed scheme lies on a root hyperplane, scheme-theoretically. -/
def ToralWeylFreeStatement : Prop :=
  ∀ (k : Type u) [Field k] (ι : Type v) [Finite ι] (X : Type w) (Y : Type z)
    [AddCommGroup X] [AddCommGroup Y] [Module.Free ℤ X] [Module.Finite ℤ X]
    [Module.Free ℤ Y] [Module.Finite ℤ Y] (P : RootDatum ι X Y) [P.IsReduced] (b : P.Base),
    GoodCharacteristic k b →
      ∀ w : P.weylGroup, w ≠ 1 → ∃ i : ι,
        toralLinear k (P.root i) ∈ Ideal.span
          (Set.range fun a : toralAlgebra k X => toralAction k P w a - a)

end Langlands.Ngo

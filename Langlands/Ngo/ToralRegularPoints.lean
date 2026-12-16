import Langlands.Ngo.ToralQuotient
import Langlands.Ngo.GoodCharacteristic
import Mathlib.FieldTheory.IsSepClosed

set_option autoImplicit false
noncomputable section

universe u v w z t

namespace Langlands.Ngo

/-- Regular points over separably closed extensions have lifts forming a right Weyl torsor. -/
def ToralRegularPointsStatement : Prop :=
  ∀ (k : Type u) [Field k] (ι : Type v) [Finite ι] (X : Type w) (Y : Type z)
    [AddCommGroup X] [AddCommGroup Y] [Module.Free ℤ X] [Module.Finite ℤ X]
    [Module.Free ℤ Y] [Module.Finite ℤ Y] (P : RootDatum ι X Y) [P.IsReduced] (b : P.Base),
    GoodCharacteristic k b →
      ∀ (K : Type t) [Field K] [IsSepClosed K] [Algebra k K]
        (a : toralInvariants k P →ₐ[k] K), a (rootDiscriminant k P) ≠ 0 →
        (∃ x : toralAlgebra k X →ₐ[k] K, x.comp (toralInvariants k P).val = a) ∧
        (∀ x y : toralAlgebra k X →ₐ[k] K, x.comp (toralInvariants k P).val = a →
          y.comp (toralInvariants k P).val = a →
          ∃! w : P.weylGroup, x.comp (toralAction k P w) = y)

end Langlands.Ngo

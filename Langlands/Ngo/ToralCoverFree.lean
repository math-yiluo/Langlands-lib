import Langlands.Ngo.GoodCharacteristic
import Langlands.Ngo.ToralQuotient
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-! # Freeness and faithful flatness of the toral cover -/

set_option autoImplicit false

open AlgebraicGeometry

universe u v w z

namespace Langlands.Ngo

/-- Polynomial functions on the full toral Lie algebra have a basis over the
invariants indexed by a set of size the order of the Weyl group. -/
def ToralCoverFreeStatement : Prop :=
  ∀ (k : Type u) [Field k] (ι : Type v) [Finite ι] (X : Type w) (Y : Type z)
    [AddCommGroup X] [AddCommGroup Y] [Module.Free ℤ X] [Module.Finite ℤ X]
    [Module.Free ℤ Y] [Module.Finite ℤ Y] (P : RootDatum ι X Y) [P.IsReduced] (b : P.Base),
    GoodCharacteristic k b →
      Nonempty (Module.Basis (Fin (Nat.card P.weylGroup)) (toralInvariants k P) (toralAlgebra k X))

/-- Flatness and surjectivity of the quotient map on schemes. -/
def ToralCoverFlatStatement : Prop :=
  ∀ (k : Type u) [Field k] (ι : Type v) [Finite ι] (X : Type u) (Y : Type z)
    [AddCommGroup X] [AddCommGroup Y] [Module.Free ℤ X] [Module.Finite ℤ X]
    [Module.Free ℤ Y] [Module.Finite ℤ Y] (P : RootDatum ι X Y) [P.IsReduced] (b : P.Base),
    GoodCharacteristic k b → Flat (toralCover k P).left ∧ Surjective (toralCover k P).left

end Langlands.Ngo

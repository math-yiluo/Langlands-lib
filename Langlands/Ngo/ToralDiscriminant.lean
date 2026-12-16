import Langlands.Ngo.ToralQuotient
import Langlands.Ngo.GoodCharacteristic

set_option autoImplicit false
noncomputable section

universe u v w z t

open AlgebraicGeometry

namespace Langlands.Ngo

/-- The reduced split discriminant and the regular opens downstairs and upstairs. -/
def ToralDiscriminantStatement : Prop :=
  ∀ (k : Type u) [Field k] (ι : Type v) [Finite ι] (X : Type u) (Y : Type z)
    [AddCommGroup X] [AddCommGroup Y] [Module.Free ℤ X] [Module.Finite ℤ X]
    [Module.Free ℤ Y] [Module.Finite ℤ Y] (P : RootDatum ι X Y) [P.IsReduced] (b : P.Base),
    GoodCharacteristic k b →
      rootDiscriminant k P ∈ nonZeroDivisors (toralInvariants k P) ∧
      (Ideal.span {rootDiscriminant k P}).IsRadical ∧
      Dense (toralRegular k P : Set (toralBase k P).left) ∧
      (toralRegular k P : Set (toralBase k P).left).Nonempty ∧
      (IsEmpty ι → rootDiscriminant k P = 1 ∧ toralRegular k P = ⊤) ∧
      (toralCover k P).left ⁻¹ᵁ toralRegular k P =
        ⨅ i, PrimeSpectrum.basicOpen (toralLinear k (P.root i))

end Langlands.Ngo

import Langlands.Algebra.TensorNorm
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.IsTensorProduct

/-! # Surjectivity of the determinant norm after splitting a pushout factor -/

namespace Langlands.Algebra

universe u

/-- In a pushout of fields, the determinant norm on the extended algebra is
surjective over any coefficient algebra over a splitting field of the
original extension. -/
def PushoutTensorNormSurjective (k K M P E S : Type u)
    [Field k] [Field K] [Field M] [Field P] [Field E] [CommRing S]
    [Algebra k K] [Algebra k M] [Algebra k P] [Algebra K P] [Algebra M P]
    [IsScalarTower k K P] [IsScalarTower k M P] [Algebra.IsPushout k M K P]
    [Algebra k E] [Algebra E S] [Algebra k S] [Algebra K S]
    [IsScalarTower k E S] [IsScalarTower k K S]
    [FiniteDimensional k M] [Algebra.IsSeparable k M] [FiniteDimensional K P] : Prop :=
  (∀ m : M, ((minpoly k m).map (algebraMap k E)).Splits) →
    Nonempty (M →ₐ[k] E) → Function.Surjective (tensorNormUnits K P S)

end Langlands.Algebra

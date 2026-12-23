import Langlands.Stabilization.Descent.TamagawaIndex

/-! # Relative index under restriction to the fixed characters -/

namespace Langlands.Stabilization.Descent

open Tamagawa

universe u v

/-- The determinant, the index of the fixed image in the full image and
the size of the kernel on coinvariants in the calculation of (6.4.14). -/
def TamagawaTwistStatement : Prop :=
  ∀ (A : Type u) [AddCommGroup A] [Module.Free ℤ A] [Module.Finite ℤ A]
    (Y : Type v) [AddCommGroup Y] (θ : A ≃+ A) (f : A →+ Y),
    (∀ a, f (θ a) = f a) →
    Function.Injective (f.comp (thetaFixed θ).subtype) →
    let d := AddMonoidHom.id A - θ.symm.toAddMonoidHom
    let k := d.range.relIndex f.ker
    let j := (f.comp (thetaFixed θ).subtype).range.relIndex f.range
    d.range ≤ f.ker ∧
    splitDet θ = (↑(thetaFixed θ ⊔ d.range).index : ℝ) ∧
    (thetaFixed θ ⊔ d.range).index = j * k ∧
    0 < splitDet θ ∧
    (j : ℝ) = splitDet θ / k

end Langlands.Stabilization.Descent

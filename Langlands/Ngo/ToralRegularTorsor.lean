import Langlands.Ngo.ToralWeylAction
import Langlands.Ngo.GoodCharacteristic
import Mathlib.AlgebraicGeometry.Morphisms.Etale

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v z

namespace Langlands.Ngo

/-- The split regular cover is finite étale surjective and the graphs of left translations
exhibit its self-pullback as the coproduct of Weyl-indexed copies of its source. -/
def ToralRegularTorsorStatement : Prop :=
  ∀ (k : Type u) [Field k] (ι : Type v) [Finite ι] (X : Type u) (Y : Type z)
    [AddCommGroup X] [AddCommGroup Y] [Module.Free ℤ X] [Module.Finite ℤ X]
    [Module.Free ℤ Y] [Module.Finite ℤ Y] (P : RootDatum ι X Y) [P.IsReduced] (b : P.Base),
    GoodCharacteristic k b →
      Finite P.weylGroup ∧ IsFinite (toralRegularCover k P) ∧ Etale (toralRegularCover k P) ∧
      Surjective (toralRegularCover k P) ∧
      Nonempty (IsColimit (Cofan.mk (pullback (toralRegularCover k P) (toralRegularCover k P))
        (toralRegularGraph k P)))

end Langlands.Ngo

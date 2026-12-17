import Langlands.Ngo.ToralRegularTorsorProof
import Langlands.GroupScheme.ConstantFiniteTorsor

/-! # The regular cover as a torsor under the constant Weyl group scheme -/

set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
universe u v z
namespace Langlands.Ngo

/-- The external left action on the actual regular cover. -/
def toralRegularAction (k : Type u) [CommRing k] {ι : Type v} [Finite ι]
    {X : Type u} {Y : Type z} [AddCommGroup X] [AddCommGroup Y] (P : RootDatum ι X Y) :
    ConstantFinite.Action P.weylGroup (toralRegularCover k P) where
  a := toralRegularTranslate k P
  comm := toralRegularTranslate_cover k P
  one := toralRegularTranslate_one k P
  mul := toralRegularTranslate_mul k P

/-- The regular toral cover with its left action by the constant Weyl group scheme. -/
def toralRegularTorsor (k : Type u) [Field k] {ι : Type v} [Finite ι] {X : Type u} {Y : Type z}
    [AddCommGroup X] [AddCommGroup Y] [Module.Free ℤ X] [Module.Finite ℤ X]
    [Module.Free ℤ Y] [Module.Finite ℤ Y] (P : RootDatum ι X Y) [P.IsReduced] (b : P.Base)
    (hk : GoodCharacteristic k b) :
    letI := (toralRegularTorsorGraph k ι X Y P b hk).1
    FppfTorsor (ConstantFinite.group (toralRegular k P).toScheme P.weylGroup) := by
  let ht := toralRegularTorsorGraph k ι X Y P b hk
  have := ht.1
  have := ht.2.2.1
  have := ht.2.2.2.1
  exact (toralRegularAction k P).torsor ht.2.2.2.2

end Langlands.Ngo

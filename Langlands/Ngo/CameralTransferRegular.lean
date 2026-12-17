import Langlands.Ngo.CameralTransfer
import Langlands.Ngo.CameralRootRegular

/-! # Transfer over the inverse image of the ambient regular open -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
universe u v w z

namespace Langlands.Ngo
namespace Cameral

variable {k : Type u} [Field k] {I : Type v} {J : Type w} [Finite I]
  {X : Type u} {Y : Type z} [AddCommGroup X] [AddCommGroup Y]
  {G : RootDatum I X Y} {H : RootDatum J X Y} (h : IsRootSubdatum G H)

/-- The condition on an affine test over the endoscopic base to lie over
    the ambient regular semisimple locus. -/
def AmbientRegular (A : Test k H) : Prop :=
  IsUnit (algebraMap (toralInvariants k G) ((transferTest k h).obj A) (rootDiscriminant k G))

/-- A bijection on fixed points induces a bijection on the root subgroups
    when the ambient discriminant is a unit. -/
theorem transferRootPoints_bijective {b : G.Base}
    (hg : GoodCharacteristic k b) (A : Test k H)
    (hr : AmbientRegular h A)
    (hf : Function.Bijective (transferPoints h A)) :
    Function.Bijective (transferRootPoints h A) := by
  constructor
  · intro x y he
    exact Subtype.ext (hf.1 (congrArg Subtype.val he))
  · intro a
    let x := (hf.2 a.val).choose
    exact ⟨⟨x, mem_rootPoints_of_unit (A := (transferTest k h).obj A) hg hr x⟩,
      Subtype.ext (hf.2 a.val).choose_spec⟩

theorem AmbientRegular.extend {A : Test k H} (hr : AmbientRegular h A)
    (B : CommAlgCat.{u} (CommRingCat.of A)) :
    AmbientRegular h ((AffineWeil.restrictScalars (toralInvariants k H) A).obj B) :=
  IsUnit.map (algebraMap A B) hr

/-- A pointwise regular comparison gives both isomorphisms over any affine
    base mapping to the ambient regular open. -/
theorem transfer_isIso_of_bijective {A : Test k H} (hr : AmbientRegular h A)
    (hf : ∀ B : Test k H, AmbientRegular h B →
      Function.Bijective (transferPoints h B) ∧ Function.Bijective (transferRootPoints h B)) :
    IsIso (Functor.whiskerLeft (AffineWeil.restrictScalars (toralInvariants k H) A)
      (transferFixed k h)) ∧
    IsIso (Functor.whiskerLeft (AffineWeil.restrictScalars (toralInvariants k H) A)
      (transferRoot k h)) := by
  constructor
  · refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
    intro B
    rw [ConcreteCategory.isIso_iff_bijective]
    exact (hf _ (AmbientRegular.extend h hr B)).1
  · refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
    intro B
    rw [ConcreteCategory.isIso_iff_bijective]
    exact (hf _ (AmbientRegular.extend h hr B)).2

end Cameral

open Cameral

/-- Split comparison on the ambient regular locus, tested on all affine bases. -/
def CameralTransferRegularStatement : Prop :=
  ∀ (k : Type u) [Field k] (I : Type v) (J : Type w) [Finite I] [Finite J]
    (X : Type u) (Y : Type z) [AddCommGroup X] [AddCommGroup Y]
    [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y]
    (G : RootDatum I X Y) (H : RootDatum J X Y) [G.IsReduced] [H.IsReduced]
    (h : IsRootSubdatum G H) (b : G.Base) (c : H.Base),
    GoodCharacteristic k b → GoodCharacteristic k c → ∀ A : Test k H,
    AmbientRegular h A →
      IsUnit (algebraMap (toralInvariants k H) A (rootDiscriminant k H)) ∧
      Function.Bijective (transferPoints h A) ∧ Function.Bijective (transferRootPoints h A)

end Langlands.Ngo

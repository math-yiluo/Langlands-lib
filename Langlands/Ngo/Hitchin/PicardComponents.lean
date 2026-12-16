import Langlands.Ngo.Hitchin.Picard
import Langlands.GroupScheme.TorsorPseudofunctor

/-! # Equivalence by connected families of torsors

Geometric components and the finiteness predicate of Ngô §4.10.
-/

noncomputable section
universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme

namespace Langlands.Ngo.Hitchin

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))
  (H : CommGroupScheme X.left) {S : Over (Spec (CommRingCat.of k))}

/-- Inclusion of the copy of the curve at a rational parameter. -/
def parameterFiber (s : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ S) :
    Over.mk (𝟙 X.left) ⟶ family X S :=
  Over.homMk (pullback.lift (X.hom ≫ s.left) (𝟙 X.left) (by simp)) (by
    exact pullback.lift_snd _ _ _)

/-- Restriction of a family to a single torsor, including the identification
of the pullback of the group along the identity with the original group. -/
def picardFiber (s : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ S) :
    FppfTorsor.Fiber H.toGrp (family X S) ⥤ FppfTorsor H.toGrp :=
  FppfTorsor.reindex H.toGrp (parameterFiber X s) ⋙
    FppfTorsor.changeGroupFunctor (baseChangeIdIso H.toGrp)

/-- Generators of equivalence by connected families of torsors. -/
inductive PicardStep : FppfTorsor H.toGrp → FppfTorsor H.toGrp → Prop
  | iso {P Q} (i : P ≅ Q) : PicardStep P Q
  | family {S : Over (Spec (CommRingCat.of k))} [ConnectedSpace S.left]
      (s t : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ S)
      (P : FppfTorsor.Fiber H.toGrp (Hitchin.family X S)) :
      PicardStep ((picardFiber X H s).obj P) ((picardFiber X H t).obj P)

/-- The component set in the description by chains of connected families. -/
def picardComponents : Type (u + 1) := Quot (PicardStep X H)

/-- The component of a torsor. -/
def picardClass : FppfTorsor H.toGrp → picardComponents X H := Quot.mk _

theorem picardClass_surjective : Function.Surjective (picardClass X H) :=
  fun q => Quot.inductionOn q fun P => ⟨P, rfl⟩

theorem picardClass_eq_iff (P Q : FppfTorsor H.toGrp) :
    picardClass X H P = picardClass X H Q ↔ Relation.EqvGen (PicardStep X H) P Q :=
  ⟨Quot.eqvGen_exact, Quot.eqvGen_sound⟩

theorem picardClass_iso {P Q : FppfTorsor H.toGrp} (i : P ≅ Q) :
    picardClass X H P = picardClass X H Q :=
  Quot.sound (.iso i)

theorem picardClass_family [ConnectedSpace S.left]
    (s t : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ S)
    (P : FppfTorsor.Fiber H.toGrp (family X S)) :
    picardClass X H ((picardFiber X H s).obj P) =
      picardClass X H ((picardFiber X H t).obj P) :=
  Quot.sound (.family s t P)

/-- Maps on components are precisely torsor invariants constant in every
connected family. -/
def picardComponentsEquiv (A : Type v) :
    (picardComponents X H → A) ≃
      {f : FppfTorsor H.toGrp → A // ∀ P Q, PicardStep X H P Q → f P = f Q} where
  toFun g := ⟨g ∘ picardClass X H, fun _ _ h => congrArg g (Quot.sound h)⟩
  invFun f := Quot.lift f.val f.property
  left_inv g := by
    funext q
    obtain ⟨P, rfl⟩ := picardClass_surjective X H q
    rfl
  right_inv _ := rfl

/-- Ngô §4.10.5, applied over a geometric field with `H = J_a`. -/
def Anisotropic : Prop := Finite (picardComponents X H)

end Langlands.Ngo.Hitchin

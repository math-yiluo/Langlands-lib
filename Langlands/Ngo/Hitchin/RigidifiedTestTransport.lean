import Langlands.Ngo.Hitchin.TestPicardAtlas
import Langlands.Ngo.Hitchin.RigidifiedGroupFunctor

/-! # Transporting the group law of a framed presentation -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.AlgebraicSpace

namespace Langlands.Ngo.Hitchin

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000

namespace MarkedTests
variable {B S S' : Scheme.{u}} (D : MarkedTests B S) (P : CommGroupScheme B)

/-- Classification by the points of the specified group, keeping the multiplication. -/
structure GroupModel where
  point (T : Over B) : D.Framed T → (T ⟶ P.X)
  surj : ∀ T, Function.Surjective (point T)
  eq_iff : ∀ T R L, point T R = point T L ↔ Nonempty (R ⟶ L)
  thin : ∀ T (R L : D.Framed T), Subsingleton (R ⟶ L)
  natural : ∀ {V T : Over B} (g : V ⟶ T) (R : D.Framed T),
    point V (D.restrict g R) = g ≫ point T R
  product : ∀ (T : Over B) [IsCommMonObj ((baseChange (D.L.obj T).hom).obj D.G).X]
    (R L : D.Framed T), ∃ K : FppfTorsor.ContractedProduct R.torsor L.torsor,
      point T (R.product L K) = point T R * point T L

variable {D P} {E : MarkedTests B S'} (C : D.Comparison E)

def Comparison.Multiplicative : Prop :=
  ∀ (T : Over B) [IsCommMonObj ((baseChange (D.L.obj T).hom).obj D.G).X]
    [IsCommMonObj ((baseChange (E.L.obj T).hom).obj E.G).X]
    (R L : D.Framed T) (K : FppfTorsor.ContractedProduct R.torsor L.torsor),
    ∃ W : FppfTorsor.ContractedProduct ((C.functor T).obj R).torsor ((C.functor T).obj L).torsor,
      (C.functor T).obj (R.product L K) =
        ((C.functor T).obj R).product ((C.functor T).obj L) W

theorem factor_multiplicative (D : MarkedTests B S) (Y : Over S) (L : Over B ⥤ Over Y.left)
    (e : D.L ≅ L ⋙ Over.map Y.hom) : (D.factorComparison Y L e).Multiplicative := by
  intro T _ _ R Q K
  let m := (D.transportTests e).m T
  let b := FppfTorsor.Patch.BaseChange.group D.G Y.hom (L.obj T)
  let R' := (FramedTorsor.changeGroup b (Over.mk m)).obj R
  let Q' := (FramedTorsor.changeGroup b (Over.mk m)).obj Q
  let K' : FppfTorsor.ContractedProduct R'.torsor Q'.torsor := K.changeGroup b
  have w : 𝟙 T.left ≫ m = D.m T ≫ (e.hom.app T).left := Category.id_comp _
  refine ⟨FramedTorsor.restrictProduct D.G (A := Over.mk (D.m T)) (B := Over.mk m)
    (e.hom.app T) (𝟙 T.left) w R' Q' K', ?_⟩
  exact FramedTorsor.restrict_product D.G (A := Over.mk (D.m T)) (B := Over.mk m)
    (e.hom.app T) (𝟙 T.left) w R' Q' K'

namespace GroupModel
variable (M : D.GroupModel P)

/-- Use any preimage of the test object under the equivalence. -/
def via (T : Over B) (R : E.Framed T) : T ⟶ P.X :=
  have := C.equiv T
  M.point T ((C.functor T).objPreimage R)

theorem via_eq {T : Over B} {R : D.Framed T} {L : E.Framed T}
    (i : (C.functor T).obj R ⟶ L) : via C M T L = M.point T R := by
  have := C.equiv T
  exact (M.eq_iff T _ R).mpr ⟨(C.functor T).preimage
    (((C.functor T).objObjPreimageIso L).hom ≫ Groupoid.inv i)⟩

/-- A comparison respecting products transports the original group law. -/
def transfer (hm : C.Multiplicative)
    (hc : ∀ T, IsCommMonObj ((baseChange (D.L.obj T).hom).obj D.G).X)
    (ha : ∀ T, IsAffineHom ((baseChange (E.L.obj T).hom).obj E.G).X.hom) : E.GroupModel P where
  point := via C M
  surj T y := by
    obtain ⟨R, rfl⟩ := M.surj T y
    exact ⟨_, via_eq C M (R := R) (𝟙 _)⟩
  eq_iff T R L := by
    have := C.equiv T
    let F := C.functor T
    let i := F.objObjPreimageIso R
    let j := F.objObjPreimageIso L
    change M.point T (F.objPreimage R) = M.point T (F.objPreimage L) ↔ _
    rw [M.eq_iff]
    exact ⟨fun ⟨a⟩ => ⟨i.inv ≫ F.map a ≫ j.hom⟩,
      fun ⟨a⟩ => ⟨F.preimage (i.hom ≫ a ≫ j.inv)⟩⟩
  thin T R L := by
    have := C.equiv T
    let F := C.functor T
    let i := F.objObjPreimageIso R
    let j := F.objObjPreimageIso L
    constructor
    intro a b
    have h := (M.thin T _ _).elim (F.preimage (i.hom ≫ a ≫ j.inv))
      (F.preimage (i.hom ≫ b ≫ j.inv))
    apply (cancel_epi i.hom).mp
    apply (cancel_mono j.inv).mp
    simpa only [F.map_preimage, Category.assoc] using congrArg F.map h
  natural {V T} g R := by
    have := C.equiv T
    let Q := (C.functor T).objPreimage R
    let i := (C.functor T).objObjPreimageIso R
    obtain ⟨j⟩ := C.compat g Q
    let F := FramedTorsor.restrict E.G (A := Over.mk (E.m V)) (B := Over.mk (E.m T))
      (E.L.map g) g.left (E.natural g)
    exact (via_eq C M (j ≫ F.map i.hom)).trans (M.natural g Q)
  product T _ R L := by
    have := C.equiv T
    have := hc T
    have := ha T
    let F := C.functor T
    let i := F.objObjPreimageIso R
    let j := F.objObjPreimageIso L
    obtain ⟨K, hk⟩ := M.product T (F.objPreimage R) (F.objPreimage L)
    obtain ⟨W, hw⟩ := hm T _ _ K
    let A := R.contraction L
    let a := FramedTorsor.productMap _ _ W A i.hom j.hom
    exact ⟨A, (via_eq C M (eqToHom hw ≫ a)).trans hk⟩

end GroupModel
end MarkedTests

namespace MarkedTests.GroupModel
variable {B : Scheme.{u}} {X A : Over B} {C : Over X.left} {J : CommGroupScheme C.left}
  {a : Parameter X C A} {x : A ⟶ X} {P : CommGroupScheme A.left}

def ofRepresentation (R : RigidifiedRepresentation X J a x) :
    (markedParameterTests X J a x).GroupModel R.group where
  point _ := R.point
  surj := R.point_surjective
  eq_iff _ U V := (R.point_eq_iff U V).trans Groupoid.isIsomorphic_iff_nonempty_hom
  thin := R.thin
  natural g Q := R.point_natural g Q
  product T _ := R.product T

variable (M : (markedParameterTests X J a x).GroupModel P)

private def classify (T : Over A.left) :
    (rigidifiedClasses X J a x).obj (op T) ≃ (T ⟶ P.X) :=
  let f : (rigidifiedClasses X J a x).obj (op T) → (T ⟶ P.X) := Quotient.lift (M.point T)
    (fun R L h => (M.eq_iff T R L).mpr (Groupoid.isIsomorphic_iff_nonempty_hom.mp h))
  Equiv.ofBijective f (by
    constructor
    · intro r l
      refine Quotient.inductionOn₂ r l fun R L h => ?_
      exact Quotient.sound (Groupoid.isIsomorphic_iff_nonempty_hom.mpr ((M.eq_iff T R L).mp h))
    · intro y
      obtain ⟨R, rfl⟩ := M.surj T y
      exact ⟨Quotient.mk _ R, rfl⟩)

private def represents : rigidifiedClasses X J a x ≅ (schemeYoneda A.left).obj P.X :=
  NatIso.ofComponents (fun T =>
    ((M.classify T.unop).trans Equiv.ulift.{u+1,u}.symm).toIso) (by
    intro T V f
    apply ConcreteCategory.hom_ext
    intro q
    refine Quotient.inductionOn q fun R => ?_
    exact congrArg ULift.up (M.natural f.unop R))

/-- Return to the presheaf of isomorphism classes with the same group. -/
def representation (h : Smooth P.X.hom) : RigidifiedRepresentation X J a x where
  group := P
  smooth := h
  represents := M.represents
  thin := M.thin
  product T := @M.product T
    ((CommGroupScheme.baseChange ((parameterTests X a).obj T).hom).obj J).comm

end MarkedTests.GroupModel
end Langlands.Ngo.Hitchin

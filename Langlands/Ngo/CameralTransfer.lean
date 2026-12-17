import Langlands.Ngo.CameralRootCondition
import Langlands.Ngo.Endoscopy.WeylInclusion
import Langlands.Ngo.ToralTransfer
import Langlands.GroupScheme.AffineWeilTorusAdjunction
import Mathlib.RingTheory.TensorProduct.Maps

/-! # Restricting equivariant torus points along a split root subdatum -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped TensorProduct
universe u v w z

namespace Langlands.Ngo.Cameral

variable (k : Type u) [Field k] {I : Type v} {J : Type w} {X : Type u} {Y : Type z}
  [AddCommGroup X] [AddCommGroup Y] {G : RootDatum I X Y} {H : RootDatum J X Y}
  (h : IsRootSubdatum G H)

theorem transfer_action (w : H.weylGroup) :
    toralAction k G (weylInclusion h w) = toralAction k H w := by
  change toralMap k (weylInclusion h w).val.weightEquiv.toLinearMap =
    toralMap k w.val.weightEquiv.toLinearMap
  rw [weylInclusion_weight]

include h in
theorem invariants_le : toralInvariants k G ≤ toralInvariants k H := by
  intro a ha w
  exact (congrArg (fun f => f a) (transfer_action k h w).symm).trans (ha _)

/-- The map of the two characteristic bases in the split case. -/
abbrev transferBase := toralTransfer k G H (invariants_le k h)

abbrev transferAlgebra : Algebra (toralInvariants k G) (toralInvariants k H) :=
  (Subalgebra.inclusion (invariants_le k h)).toRingHom.toAlgebra

/-- View an algebra over the smaller Weyl group's quotient as one over the
ambient quotient by composing its structure map with the inclusion. -/
abbrev transferTest : Test k H ⥤ Test k G :=
  letI := transferAlgebra k h
  AffineWeil.restrictScalars (toralInvariants k G) (toralInvariants k H)

variable {k}

/-- The quotient map on the two tensor products of the common toral algebra. -/
def transferRing (A : Test k H) :
    coverRing k G ((transferTest k h).obj A) →+* coverRing k H A := by
  letI := transferAlgebra k h
  letI : Algebra (toralInvariants k G) A :=
    Algebra.compHom A (algebraMap (toralInvariants k G) (toralInvariants k H))
  have : IsScalarTower (toralInvariants k G) (toralInvariants k H) A :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower (toralInvariants k G) (toralInvariants k H) (toralAlgebra k X) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact (Algebra.TensorProduct.mapOfCompatibleSMul (toralInvariants k H)
    (toralInvariants k G) (toralAlgebra k X) (toralAlgebra k X) A).toRingHom

private theorem agree_add {B C : Type u} [CommRing B] [CommRing C] (f g : B →+* C)
    (x y : B) (hx : f x = g x) (hy : f y = g y) : f (x + y) = g (x + y) := by
  rw [map_add, map_add, hx, hy]

theorem transferRing_act (A : Test k H) (w : H.weylGroup)
    (t : coverRing k G ((transferTest k h).obj A)) :
    transferRing h A (FixedWeil.act (toralInvariantAction k G) _ (weylInclusion h w) t) =
      FixedWeil.act (toralInvariantAction k H) A w (transferRing h A t) := by
  induction t using TensorProduct.inductionOn with
  | tmul b a =>
    change toralAction k G (weylInclusion h w) b ⊗ₜ[toralInvariants k H] (show A from a) =
      toralAction k H w b ⊗ₜ[toralInvariants k H] (show A from a)
    rw [transfer_action]
  | add x y hx hy =>
    exact agree_add
      ((transferRing h A).comp (FixedWeil.act (toralInvariantAction k G)
        ((transferTest k h).obj A) (weylInclusion h w)).toRingHom)
      ((FixedWeil.act (toralInvariantAction k H) A w).toRingHom.comp (transferRing h A))
      x y hx hy

theorem transferRing_natural {A D : Test k H} (f : A ⟶ D)
    (t : coverRing k G ((transferTest k h).obj A)) :
    transferRing h D (coverMap ((transferTest k h).map f) t) =
      coverMap f (transferRing h A t) := by
  induction t using TensorProduct.inductionOn with
  | tmul b a => rfl
  | add x y hx hy =>
    exact agree_add ((transferRing h D).comp (coverMap ((transferTest k h).map f)))
      ((coverMap f).comp (transferRing h A)) x y hx hy

/-- Restrict an equivariant point to the cameral cover for the root subdatum. -/
def transferPoints (A : Test k H) :
    fixedPoints k G ((transferTest k h).obj A) →* fixedPoints k H A where
  toFun a := ⟨(Units.map (transferRing h A).toMonoidHom).comp a.val, by
    intro w x
    have hw : Local.characterAction G (weylInclusion h w) = Local.characterAction H w :=
      weylInclusion_weight h w
    change Units.map (transferRing h A).toMonoidHom
      (a.val (.ofAdd (Local.characterAction H w x))) = _
    rw [← hw, a.property (weylInclusion h w) x]
    exact Units.ext (transferRing_act h A w (a.val (.ofAdd x)))⟩
  map_one' := by
    apply Subtype.ext
    exact MonoidHom.ext fun _ => Units.ext (transferRing h A).map_one'
  map_mul' a b := by
    apply Subtype.ext
    exact MonoidHom.ext fun x => Units.ext ((transferRing h A).map_mul' (a.val x) (b.val x))

variable (k) in
/-- The split transfer on the fixed Weil restrictions. -/
def transferFixed : transferTest k h ⋙ fixed k G ⟶ fixed k H where
  app A := GrpCat.ofHom (transferPoints h A)
  naturality A D f := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro a
    apply Subtype.ext
    exact MonoidHom.ext fun x => Units.ext (transferRing_natural h f (a.val x))

theorem ReflectionFixed.transfer {A : Test k H} {L : Type u} [Field L]
    {x : coverRing k H A →+* L} {i : I} {j : J} (hj : ReflectionFixed x j)
    (hi : G.root i = H.root j) (hi' : G.coroot i = H.coroot j) :
    ReflectionFixed (x.comp (transferRing h A)) i := by
  intro t
  rw [← weylInclusion_ofIdx h hi hi']
  exact (congrArg x (transferRing_act h A _ t)).trans (hj _)

theorem rootValue_transfer {A : Test k H} {L : Type u} [Field L]
    (x : coverRing k H A →+* L) {i : I} {j : J} (hi : G.root i = H.root j)
    (a : fixedPoints k G ((transferTest k h).obj A)) :
    rootValue x j (transferPoints h A a) = rootValue (x.comp (transferRing h A)) i a := by
  change x (transferRing h A (a.val (.ofAdd (H.root j)))) =
    x (transferRing h A (a.val (.ofAdd (G.root i))))
  rw [hi]

private theorem value_one_iff {A : Test k G} (a : fixedPoints k G A) :
    a ∈ rootPoints k G A ↔ ∀ (L : Type u) [Field L] [IsAlgClosed L]
      (x : coverRing k G A →+* L) (i : I), ReflectionFixed x i → rootValue x i a = 1 := Iff.rfl

theorem transfer_mem {A : Test k H} (a : rootPoints k G ((transferTest k h).obj A)) :
    transferPoints h A a.val ∈ rootPoints k H A := by
  refine (value_one_iff _).2 ?_
  intro L _ _ x j hj
  let i := (h.2 j).choose
  have hi : G.root i = H.root j := (h.2 j).choose_spec.1
  have hi' : G.coroot i = H.coroot j := (h.2 j).choose_spec.2
  have he : ReflectionFixed (P := G) (A := (transferTest k h).obj A)
      (x.comp (transferRing h A)) i :=
    ReflectionFixed.transfer (k := k) h (A := A) (x := x) hj hi hi'
  have ht : rootValue x j (transferPoints h A a.val) =
      rootValue (P := G) (A := (transferTest k h).obj A) (x.comp (transferRing h A)) i a.val :=
    rootValue_transfer (k := k) h (A := A) x hi a.val
  exact ht.trans ((value_one_iff a.val).1 a.property L (x.comp (transferRing h A)) i he)

/-- The root condition passes to every root subdatum. -/
def transferRootPoints (A : Test k H) :
    rootPoints k G ((transferTest k h).obj A) →* rootPoints k H A :=
  ((transferPoints h A).comp (rootPoints k G ((transferTest k h).obj A)).subtype).codRestrict
    (rootPoints k H A) (fun a => transfer_mem h a)

variable (k)

/-- Split endoscopic transfer on the subgroups defined by the root condition. -/
def transferRoot : transferTest k h ⋙ rootFunctor k G ⟶ rootFunctor k H where
  app A := GrpCat.ofHom (transferRootPoints h A)
  naturality A D f := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro a
    apply Subtype.ext
    exact ConcreteCategory.congr_hom ((transferFixed k h).naturality f) a.val

theorem transferRoot_inclusion :
    transferRoot k h ≫ inclusion k H =
      Functor.whiskerLeft (transferTest k h) (inclusion k G) ≫ transferFixed k h := by
  rfl

end Langlands.Ngo.Cameral

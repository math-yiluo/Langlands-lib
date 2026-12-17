import Langlands.Ngo.Local.CameralArc
import Langlands.Ngo.ToralWeylAction
import Langlands.Ngo.ToralRootPrimeProof
import Langlands.GroupScheme.FixedWeil

/-! # The reflection condition in the fixed Weil restriction -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped TensorProduct
universe u v z

namespace Langlands.Ngo.Cameral

variable (k : Type u) [Field k] {ι : Type v} {X : Type u} {Y : Type z}
  [AddCommGroup X] [AddCommGroup Y] (P : RootDatum ι X Y)

/-- The functor of equivariant maps from the cameral cover to the split torus. -/
abbrev fixed := FixedWeil.pointFunctor (toralInvariantAction k P) (Local.characterAction P)

abbrev Test := CommAlgCat.{u} (CommRingCat.of (toralInvariants k P))

abbrev coverRing (A : Test k P) := toralAlgebra k X ⊗[toralInvariants k P] A

abbrev fixedPoints (A : Test k P) :=
  FixedWeil.points (toralInvariantAction k P) (Local.characterAction P) A

variable {k P} {A C : Test k P} {L : Type u} [Field L]

/-- The point is fixed by the reflection of the specified root. -/
def ReflectionFixed (x : coverRing k P A →+* L) (i : ι) : Prop :=
  ∀ t, x (FixedWeil.act (toralInvariantAction k P) A (RootPairing.weylGroup.ofIdx P i) t) = x t

/-- Evaluation of a root on an equivariant map at a point of the cover. -/
def rootValue (x : coverRing k P A →+* L) (i : ι) : fixedPoints k P A →* L where
  toFun a := x (a.val (.ofAdd (P.root i)) : coverRing k P A)
  map_one' := map_one x
  map_mul' _ _ := map_mul x _ _

/-- Ngô 2.4.5 tested on geometric points of the cover of an affine test. -/
def RootCondition (a : fixedPoints k P A) : Prop :=
  ∀ (L : Type u) [Field L] [IsAlgClosed L] (x : coverRing k P A →+* L) (i : ι),
    ReflectionFixed x i → rootValue x i a ≠ -1

private theorem mul_eq_one {M : Type u} [Group M] (s : M →* L)
    {a b : M} (ha : s a = 1) (hb : s b = 1) : s (a * b) = 1 := by
  rw [map_mul, ha, hb, one_mul]

private theorem inv_eq_one {M : Type u} [Group M] (s : M →* L)
    {a : M} (ha : s a = 1) : s a⁻¹ = 1 := by
  have h := map_mul s a⁻¹ a
  rw [inv_mul_cancel, map_one, ha, mul_one] at h
  exact h.symm

variable (k P A) in
/-- The subgroup cut out by requiring root value one on the reflection loci. -/
def rootPoints : Subgroup (fixedPoints k P A) where
  carrier := {a | ∀ (L : Type u) [Field L] [IsAlgClosed L] (x : coverRing k P A →+* L) (i : ι),
    ReflectionFixed x i → rootValue x i a = 1}
  one_mem' := by intro L _ _ x i _; exact map_one (rootValue x i)
  mul_mem' := by
    intro a b ha hb L _ _ x i hi
    exact mul_eq_one (rootValue x i) (ha L x i hi) (hb L x i hi)
  inv_mem' := by
    intro a ha L _ _ x i hi
    exact inv_eq_one (rootValue x i) (ha L x i hi)

theorem rootValue_sq (a : fixedPoints k P A) {x : coverRing k P A →+* L} {i : ι}
    (hi : ReflectionFixed x i) : rootValue x i a ^ 2 = 1 := by
  let w := RootPairing.weylGroup.ofIdx P i
  have h := a.property w (P.root i)
  change a.val (.ofAdd (P.reflection i (P.root i))) = _ at h
  rw [P.reflection_apply_self, ofAdd_neg, map_inv a.val] at h
  let t := a.val (.ofAdd (P.root i))
  have he : x (↑t⁻¹ : coverRing k P A) = x (t : coverRing k P A) := by
    rw [show t⁻¹ = _ from h]
    exact hi _
  have hm := congrArg x t.inv_mul
  rw [map_mul, he, map_one] at hm
  rw [sq]
  exact hm

theorem RootCondition.mem {a : fixedPoints k P A} (h : RootCondition a) :
    a ∈ rootPoints k P A := by
  intro L _ _ x i hi
  exact (sq_eq_one_iff.mp (rootValue_sq a hi)).resolve_right (h L x i hi)

private theorem two_ne_zero [Finite ι] {b : P.Base} (hg : GoodCharacteristic k b)
    (x : coverRing k P A →+* L) (i : ι) : (2 : L) ≠ 0 := by
  let t : k →+* L := x.comp ((algebraMap (toralAlgebra k X) (coverRing k P A)).comp
    (algebraMap k (toralAlgebra k X)))
  simpa only [map_ofNat, map_zero] using t.injective.ne (hg.two_ne_zero i)

theorem mem_rootPoints_iff [Finite ι] {b : P.Base} (hg : GoodCharacteristic k b)
    (a : fixedPoints k P A) : a ∈ rootPoints k P A ↔ RootCondition a := by
  refine ⟨fun ha L _ _ x i hi => ?_, RootCondition.mem⟩
  rw [show rootValue x i a = 1 from ha L x i hi]
  intro h
  apply two_ne_zero hg x i
  rw [← one_add_one_eq_two]
  exact eq_neg_iff_add_eq_zero.mp h

/-- Scalar extension on the cover with the toral coordinate unchanged. -/
abbrev coverMap (f : A ⟶ C) : coverRing k P A →+* coverRing k P C :=
  ((AffineWeil.tensorFunctor (toralInvariants k P) (toralAlgebra k X)).map f).hom.toRingHom

theorem ReflectionFixed.comp (f : A ⟶ C) {x : coverRing k P C →+* L} {i : ι}
    (h : ReflectionFixed x i) : ReflectionFixed (x.comp (coverMap f)) i := by
  intro t
  exact (congrArg x (FixedWeil.act_naturality (toralInvariantAction k P) f
    (RootPairing.weylGroup.ofIdx P i) t)).trans (h _)

/-- Change of test algebra preserves the reflection condition. -/
def rootMap (f : A ⟶ C) : rootPoints k P A →* rootPoints k P C :=
  ((FixedWeil.map (toralInvariantAction k P) (Local.characterAction P) f).comp
    (rootPoints k P A).subtype).codRestrict (rootPoints k P C) (by
      intro a L _ _ x i hi
      exact a.property L (x.comp (coverMap f)) i (hi.comp f))

variable (k P)

/-- The subgroup functor on affine tests. -/
def rootFunctor : Test k P ⥤ GrpCat.{u} where
  obj A := GrpCat.of (rootPoints k P A)
  map f := GrpCat.ofHom (rootMap f)
  map_id A := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro a
    apply Subtype.ext
    exact ConcreteCategory.congr_hom ((fixed k P).map_id A) a.val
  map_comp f g := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro a
    apply Subtype.ext
    exact ConcreteCategory.congr_hom ((fixed k P).map_comp f g) a.val

/-- Inclusion of the subgroup into the fixed Weil restriction. -/
def inclusion : rootFunctor k P ⟶ fixed k P where
  app A := GrpCat.ofHom (rootPoints k P A).subtype
  naturality _ _ _ := rfl

end Langlands.Ngo.Cameral

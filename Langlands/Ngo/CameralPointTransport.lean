import Langlands.Ngo.CameralRootCondition
import Langlands.Ngo.ToralIso

/-! # Changing root datum in the fixed and root functors -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped TensorProduct
universe u v v' z z'

namespace Langlands.Ngo.Cameral

variable {k : Type u} [Field k] {ι : Type v} {ι' : Type v'} {Y : Type z} {Y' : Type z'}
  {X X' : Type u} [AddCommGroup X] [AddCommGroup X'] [AddCommGroup Y] [AddCommGroup Y']
  {P : RootDatum ι X Y} {Q : RootDatum ι' X' Y'} (e : RootPairing.Equiv P Q)
  {A : Test k P} {C : Test k Q} (f : A ≃+* C)

/-- Compatibility of a test isomorphism with the change of invariant quotient. -/
def OverEquiv : Prop := ∀ r, f (algebraMap (toralInvariants k P) A r) =
  algebraMap (toralInvariants k Q) C (toralInvariantsEquiv k e r)

namespace OverEquiv

variable {e f} (h : OverEquiv e f)

include h in
theorem symm : OverEquiv e.symm f.symm := by
  intro r
  apply f.injective
  rw [RingEquiv.apply_symm_apply, h]
  exact congrArg (algebraMap _ _) ((toralInvariantsEquiv k e).apply_symm_apply r).symm

/-- The induced map of cover rings, over two different invariant algebras. -/
def cover : coverRing k P A →+* coverRing k Q C :=
  Algebra.TensorProduct.mapRingHom (toralInvariantsEquiv k e).toAlgHom.toRingHom
    (toralAlgebraEquiv k e).toAlgHom.toRingHom f.toRingHom rfl (RingHom.ext h)

@[simp] theorem cover_tmul (b : toralAlgebra k X) (t : A) :
    h.cover (b ⊗ₜ[toralInvariants k P] t) =
      toralAlgebraEquiv k e b ⊗ₜ[toralInvariants k Q] f t := by
  unfold cover
  rw [Algebra.TensorProduct.mapRingHom_tmul]
  rfl

@[simp] theorem symm_cover_cover (t : coverRing k P A) : h.symm.cover (h.cover t) = t := by
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => rw [RingHom.map_add, RingHom.map_add, ha, hb]
  | tmul a b =>
    rw [cover_tmul, cover_tmul, RingEquiv.symm_apply_apply]
    exact congrArg (fun c => c ⊗ₜ[toralInvariants k P] b)
      ((toralAlgebraEquiv k e).symm_apply_apply a)

@[simp] theorem cover_symm_cover (t : coverRing k Q C) : h.cover (h.symm.cover t) = t := by
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => rw [RingHom.map_add, RingHom.map_add, ha, hb]
  | tmul a b =>
    rw [cover_tmul, cover_tmul, RingEquiv.apply_symm_apply]
    exact congrArg (fun c => c ⊗ₜ[toralInvariants k Q] b)
      ((toralAlgebraEquiv k e).apply_symm_apply a)

theorem cover_act (w : P.weylGroup) (t : coverRing k P A) :
    h.cover (FixedWeil.act (toralInvariantAction k P) A w t) =
      FixedWeil.act (toralInvariantAction k Q) C (toralWeylEquiv e w) (h.cover t) := by
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add (FixedWeil.act _ _ _), RingHom.map_add, ha, hb,
      RingHom.map_add, map_add (FixedWeil.act _ _ _)]
  | tmul a b =>
    rw [cover_tmul, FixedWeil.act, FixedWeil.act, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul, cover_tmul]
    exact congrArg (fun c => c ⊗ₜ[toralInvariants k Q] f b) (toralAlgebraEquiv_action k e w a)

theorem weyl_ofIdx (e : RootPairing.Equiv P Q) (i : ι) :
    toralWeylEquiv e (RootPairing.weylGroup.ofIdx P i) =
      RootPairing.weylGroup.ofIdx Q (e.indexEquiv i) := by
  apply Subtype.ext
  apply RootPairing.Equiv.weightHom_injective Q
  ext y
  change e.weightEquiv (P.reflection i (e.weightEquiv.symm y)) = Q.reflection (e.indexEquiv i) y
  rw [e.weightEquiv_reflection, LinearEquiv.apply_symm_apply]

/-- Transport the torus value on the cover as well as the character used to test it. -/
def points : fixedPoints k P A →* fixedPoints k Q C where
  toFun a := ⟨(Units.map h.cover.toMonoidHom).comp (a.val.comp
    e.weightEquiv.symm.toAddEquiv.toMultiplicative.toMonoidHom), by
    intro w x
    obtain ⟨v, rfl⟩ := (toralWeylEquiv e).surjective w
    obtain ⟨y, rfl⟩ := e.weightEquiv.surjective x
    change Units.map h.cover.toMonoidHom (a.val (.ofAdd (e.weightEquiv.symm
      (toralWeylEquiv e v • e.weightEquiv y)))) = Units.map _
        (Units.map h.cover.toMonoidHom (a.val (.ofAdd (e.weightEquiv.symm (e.weightEquiv y)))))
    rw [toralWeylEquiv_smul, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    rw [show a.val (.ofAdd (v • y)) = _ from a.property v y]
    exact Units.ext (h.cover_act v _)⟩
  map_one' := by
    apply Subtype.ext
    apply MonoidHom.ext
    intro x
    exact map_one (Units.map h.cover.toMonoidHom)
  map_mul' a b := by
    apply Subtype.ext
    apply MonoidHom.ext
    intro x
    exact map_mul (Units.map h.cover.toMonoidHom) _ _

@[simp] theorem points_apply (a : fixedPoints k P A) (x : X) :
    (h.points a).val (.ofAdd (e.weightEquiv x)) =
      Units.map h.cover.toMonoidHom (a.val (.ofAdd x)) := by
  change Units.map _ (a.val (.ofAdd (e.weightEquiv.symm (e.weightEquiv x)))) = _
  rw [LinearEquiv.symm_apply_apply]

@[simp] theorem symm_points_points (a : fixedPoints k P A) : h.symm.points (h.points a) = a := by
  apply Subtype.ext
  apply MonoidHom.ext
  intro x
  have hx : e.symm.weightEquiv (e.weightEquiv x.toAdd) = x.toAdd :=
    e.weightEquiv.symm_apply_apply _
  have hy := h.symm.points_apply (h.points a) (e.weightEquiv x.toAdd)
  refine (congrArg (fun y => (h.symm.points (h.points a)).val (.ofAdd y)) hx.symm).trans ?_
  refine hy.trans ((congrArg (Units.map h.symm.cover.toMonoidHom)
    (h.points_apply a x.toAdd)).trans ?_)
  exact Units.ext (h.symm_cover_cover (a.val x))

@[simp] theorem points_symm_points (a : fixedPoints k Q C) : h.points (h.symm.points a) = a := by
  apply Subtype.ext
  apply MonoidHom.ext
  intro x
  have hx : e.weightEquiv (e.symm.weightEquiv x.toAdd) = x.toAdd :=
    e.weightEquiv.apply_symm_apply _
  have hy := h.points_apply (h.symm.points a) (e.symm.weightEquiv x.toAdd)
  refine (congrArg (fun y => (h.points (h.symm.points a)).val (.ofAdd y)) hx.symm).trans ?_
  refine hy.trans ((congrArg (Units.map h.cover.toMonoidHom)
    (h.symm.points_apply a x.toAdd)).trans ?_)
  exact Units.ext (h.cover_symm_cover (a.val x))

/-- The fixed points on isomorphic cameral covers are identified as groups. -/
def pointsEquiv : fixedPoints k P A ≃* fixedPoints k Q C :=
  { h.points with
    invFun := h.symm.points
    left_inv := h.symm_points_points
    right_inv := h.points_symm_points }

theorem reflection {L : Type u} [Field L] (x : coverRing k Q C →+* L) (i : ι)
    (hj : ReflectionFixed x (e.indexEquiv i)) : ReflectionFixed (x.comp h.cover) i := by
  intro t
  rw [RingHom.comp_apply, cover_act, weyl_ofIdx]
  exact hj _

theorem rootValue_points {L : Type u} [Field L] (x : coverRing k Q C →+* L) (i : ι)
    (a : fixedPoints k P A) : rootValue x (e.indexEquiv i) (h.points a) =
      rootValue (x.comp h.cover) i a := by
  have he : e.weightEquiv (P.root i) = Q.root (e.indexEquiv i) := e.root_weightMap_apply P Q i
  exact congrArg (fun u : (coverRing k Q C)ˣ => x u)
    ((congrArg (fun y => (h.points a).val (.ofAdd y)) he.symm).trans (h.points_apply a _))

theorem mem {a : fixedPoints k P A} (ha : a ∈ rootPoints k P A) :
    h.points a ∈ rootPoints k Q C := by
  intro L _ _ x j hj
  obtain ⟨i, rfl⟩ := e.indexEquiv.surjective j
  exact (h.rootValue_points x i a).trans (ha L (x.comp h.cover) i (h.reflection x i hj))

theorem mem_iff (a : fixedPoints k P A) : h.points a ∈ rootPoints k Q C ↔ a ∈ rootPoints k P A := by
  refine ⟨fun ha => ?_, h.mem⟩
  rw [← h.symm_points_points a]
  exact h.symm.mem ha

end OverEquiv
end Langlands.Ngo.Cameral

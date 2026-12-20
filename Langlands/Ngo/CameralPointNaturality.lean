import Langlands.Ngo.CameralPointTransport

/-! # Naturality of the cameral change of coordinates -/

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

namespace OverEquiv

variable {e f} (h : OverEquiv e f)

variable {A' : Test k P} {C' : Test k Q} {f' : A' ≃+* C'} (h' : OverEquiv e f')
  (g : A ⟶ A') (g' : C ⟶ C') (hg : ∀ a : A, f' (g.hom a) = g'.hom (f a))

theorem map_tmul {A A' : Test k P} (g : A ⟶ A') (b : toralAlgebra k X) (a : A) :
    coverMap g (b ⊗ₜ[toralInvariants k P] a) = b ⊗ₜ[toralInvariants k P] g.hom a :=
  Algebra.TensorProduct.map_tmul (AlgHom.id _ _) g.hom b a

include hg in
theorem cover_map (t : coverRing k P A) : h'.cover (coverMap g t) = coverMap g' (h.cover t) := by
  induction t using TensorProduct.inductionOn with
  | add a b ha hb =>
    rw [RingHom.map_add, RingHom.map_add, RingHom.map_add, RingHom.map_add, ha, hb]
  | tmul a b => rw [map_tmul, cover_tmul, cover_tmul, map_tmul, hg]

theorem fixed_ext (e : RootPairing.Equiv P Q) {a b : fixedPoints k Q C}
    (ht : ∀ y, a.val (.ofAdd (e.weightEquiv y)) = b.val (.ofAdd (e.weightEquiv y))) : a = b := by
  apply Subtype.ext
  apply MonoidHom.ext
  intro x
  obtain ⟨y, hy⟩ := e.weightEquiv.surjective x.toAdd
  exact (congrArg (fun z => a.val (.ofAdd z)) hy.symm).trans
    ((ht y).trans (congrArg (fun z => b.val (.ofAdd z)) hy))

theorem fixed_map_apply {A A' : Test k P} (g : A ⟶ A') (a : fixedPoints k P A)
    (x : Multiplicative X) :
    (((fixed k P).map g a : fixedPoints k P A')).val x =
      Units.map (coverMap g).toMonoidHom (a.val x) := rfl

include hg in
theorem points_map (a : fixedPoints k P A) :
    h'.points ((fixed k P).map g a) = (fixed k Q).map g' (h.points a) := by
  apply fixed_ext e
  intro z
  refine (h'.points_apply _ z).trans ?_
  refine (congrArg (Units.map h'.cover.toMonoidHom) (fixed_map_apply g a _)).trans ?_
  refine Eq.trans ?_ (fixed_map_apply g' (h.points a) _).symm
  refine Eq.trans ?_ (congrArg (Units.map (coverMap g').toMonoidHom) (h.points_apply a z)).symm
  exact Units.ext (h.cover_map h' g g' hg (a.val (.ofAdd z)))

/-- Character evaluation commutes with change of root datum on any test. -/
theorem eval_points {D : Type u} [CommRing D] (x : coverRing k Q C →+* D)
    (y : coverRing k P A →+* D) (hx : ∀ t, x (h.cover t) = y t)
    (a : fixedPoints k P A) (z : X) :
    Units.map x.toMonoidHom ((h.points a).val (.ofAdd (e.weightEquiv z))) =
      Units.map y.toMonoidHom (a.val (.ofAdd z)) :=
  (congrArg (Units.map x.toMonoidHom) (h.points_apply a z)).trans (Units.ext (hx _))

end OverEquiv
end Langlands.Ngo.Cameral

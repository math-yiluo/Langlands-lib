import Langlands.Ngo.CameralScalarCover

/-! # Scalar extension of the fixed point and root functors -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
universe u v w z

namespace Langlands.Ngo.Cameral

variable {k K : Type u} [Field k] [Field K] {I : Type v} {J : Type w}
  {X : Type u} {Y : Type z} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum I X Y}
  {A : Test k P} {B : Test K P}

/-- A map of cover rings compatible with the Weyl action, allowing different fields. -/
structure CoverHom (A : Test k P) (B : Test K P) where
  hom : coverRing k P A →+* coverRing K P B
  act (w : P.weylGroup) (t : coverRing k P A) :
    hom (FixedWeil.act (toralInvariantAction k P) A w t) =
      FixedWeil.act (toralInvariantAction K P) B w (hom t)

namespace CoverHom

variable (f : CoverHom A B)

/-- Postcompose the torus point with a map on the cover rings. -/
def onFixed : fixedPoints k P A →* fixedPoints K P B where
  toFun a := ⟨(Units.map f.hom.toMonoidHom).comp a.val, by
    intro w x
    change Units.map f.hom.toMonoidHom (a.val (.ofAdd (Local.characterAction P w x))) = _
    rw [a.property w x]
    exact Units.ext (f.act w (a.val (.ofAdd x)))⟩
  map_one' := Subtype.ext (MonoidHom.ext fun _ => Units.ext f.hom.map_one')
  map_mul' a b := Subtype.ext (MonoidHom.ext fun x => Units.ext (f.hom.map_mul' (a.val x) (b.val x)))

theorem onFixed_mem (a : rootPoints k P A) : f.onFixed a.val ∈ rootPoints K P B := by
  intro L _ _ x i hi
  have h : ReflectionFixed (x.comp f.hom) i := by
    intro t
    rw [RingHom.comp_apply, f.act, hi, RingHom.comp_apply]
  exact a.property L (x.comp f.hom) i h

/-- The same map on the subgroup defined by the root condition. -/
def onRoot : rootPoints k P A →* rootPoints K P B :=
  (f.onFixed.comp (rootPoints k P A).subtype).codRestrict (rootPoints K P B) f.onFixed_mem

variable (hf : Function.Bijective f.hom)

/-- Invert a bijective equivariant map on coordinate rings. -/
def inverse : CoverHom B A where
  hom := (RingEquiv.ofBijective f.hom hf).symm.toRingHom
  act w t := by
    let e := RingEquiv.ofBijective f.hom hf
    change e.symm _ = FixedWeil.act (toralInvariantAction k P) A w (e.symm t)
    apply e.injective
    rw [e.apply_symm_apply, show ∀ y, e (FixedWeil.act (toralInvariantAction k P) A w y) =
      FixedWeil.act (toralInvariantAction K P) B w (e y) from f.act w, e.apply_symm_apply]

/-- Transport of fixed points through an equivariant cover isomorphism. -/
def fixedEquiv : fixedPoints k P A ≃* fixedPoints K P B where
  toFun := f.onFixed
  invFun := (f.inverse hf).onFixed
  left_inv a := Subtype.ext (MonoidHom.ext fun x => Units.ext
    ((RingEquiv.ofBijective f.hom hf).symm_apply_apply (a.val x)))
  right_inv a := Subtype.ext (MonoidHom.ext fun x => Units.ext
    ((RingEquiv.ofBijective f.hom hf).apply_symm_apply (a.val x)))
  map_mul' := f.onFixed.map_mul

/-- Transport of root points through an equivariant cover isomorphism. -/
def rootEquiv : rootPoints k P A ≃* rootPoints K P B where
  toFun := f.onRoot
  invFun := (f.inverse hf).onRoot
  left_inv a := Subtype.ext ((f.fixedEquiv hf).left_inv a.val)
  right_inv a := Subtype.ext ((f.fixedEquiv hf).right_inv a.val)
  map_mul' := f.onRoot.map_mul

end CoverHom

variable [Algebra k K]

/-- Coefficient extension as an equivariant cover map. -/
def scalarHom (k : Type u) [Field k] [Algebra k K] (B : Test K P) :
    CoverHom ((scalarTest k K P).obj B) B where
  hom := scalarCover k B
  act := scalarCover_act k B

variable [Finite I] [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y]
  [Module.Finite ℤ Y] [P.IsReduced] {b : P.Base} (hg : GoodCharacteristic k b)

/-- Extending the coefficient field preserves the fixed Weil restriction. -/
def scalarFixed : scalarTest k K P ⋙ fixed k P ≅ fixed K P :=
  NatIso.ofComponents
    (fun B => ((scalarHom k B).fixedEquiv (scalarCover_bijective B hg)).toGrpIso) (by
      intro B C g
      apply GrpCat.hom_ext
      apply MonoidHom.ext
      intro a
      apply Subtype.ext
      exact MonoidHom.ext fun x => Units.ext (scalarCover_natural k g (a.val x)))

/-- Extending the coefficient field preserves the root subgroup functor. -/
def scalarRoot : scalarTest k K P ⋙ rootFunctor k P ≅ rootFunctor K P :=
  NatIso.ofComponents
    (fun B => ((scalarHom k B).rootEquiv (scalarCover_bijective B hg)).toGrpIso) (by
      intro B C g
      apply GrpCat.hom_ext
      apply MonoidHom.ext
      intro a
      apply Subtype.ext
      apply Subtype.ext
      exact MonoidHom.ext fun x => Units.ext (scalarCover_natural k g (a.val.val x)))

theorem scalarRoot_inclusion :
    (scalarRoot (K := K) hg).hom ≫ inclusion K P =
      Functor.whiskerLeft (scalarTest k K P) (inclusion k P) ≫ (scalarFixed (K := K) hg).hom := by
  rfl

variable {G : RootDatum J X Y} [Finite J] [G.IsReduced] {bG : G.Base}
  (hG : GoodCharacteristic k bG) (h : IsRootSubdatum G P)

theorem scalarFixed_transfer (B : Test K P)
    (a : fixedPoints k G ((scalarTest k K G).obj ((transferTest K h).obj B))) :
    (scalarFixed (K := K) hg).hom.app B (transferPoints h ((scalarTest k K P).obj B) a) =
      transferPoints h B ((scalarFixed (K := K) hG).hom.app ((transferTest K h).obj B) a) := by
  apply Subtype.ext
  exact MonoidHom.ext fun x => Units.ext (scalarCover_transfer k B h (a.val x))

theorem scalarRoot_transfer (B : Test K P)
    (a : rootPoints k G ((scalarTest k K G).obj ((transferTest K h).obj B))) :
    (scalarRoot (K := K) hg).hom.app B (transferRootPoints h ((scalarTest k K P).obj B) a) =
      transferRootPoints h B ((scalarRoot (K := K) hG).hom.app ((transferTest K h).obj B) a) := by
  apply Subtype.ext
  apply Subtype.ext
  exact MonoidHom.ext fun x => Units.ext (scalarCover_transfer k B h (a.val.val x))

end Langlands.Ngo.Cameral

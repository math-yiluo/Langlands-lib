import Langlands.Ngo.CameralTransferScheme
import Langlands.Ngo.Local.ArcComparison
import Langlands.Ngo.Local.EndoscopicArc
import Langlands.GroupScheme.Descent.Data

/-! # Endoscopic transfer over a formal disc -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section

universe u v w z

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme

namespace Langlands.Ngo.Local

private theorem isIso_iterated_map {S T U : Scheme.{u}} (p : T ⟶ S) (q : U ⟶ T)
    (r : U ⟶ S) (h : q ≫ p = r) {M N : GroupScheme S} (m : M ⟶ N)
    (hm : IsIso ((baseChange r).map m)) :
    IsIso ((baseChange q).map ((baseChange p).map m)) := by
  have e := Descent.pullbackComparison_naturality p q r h m
  rw [← Iso.eq_comp_inv] at e
  rw [e]
  infer_instance

variable {K : Type u} [Field K] {I : Type v} {J : Type w} {X : Type u} {Y : Type z}
  [AddCommGroup X] [AddCommGroup Y] {G : RootDatum I X Y} {H : RootDatum J X Y}
  (h : IsRootSubdatum G H) (a : toralInvariants K H →ₐ[K] PowerSeries K)
  {M : CommGroupScheme (Spec (CommRingCat.of (toralInvariants K G)))}
  {N : CommGroupScheme (Spec (CommRingCat.of (toralInvariants K H)))}
  [IsAffine M.toGrp.X.left] [IsAffine N.toGrp.X.left]
  (e : affinePointFunctor M.toGrp ≅ Cameral.rootFunctor K G)
  (f : affinePointFunctor N.toGrp ≅ Cameral.rootFunctor K H)

private theorem transferArc_spec :
    Spec.map (CommRingCat.ofHom a.toRingHom) ≫ (Cameral.transferBase K h).left =
      Spec.map (CommRingCat.ofHom (transferArc (Cameral.invariants_le K h) a).toRingHom) := by
  exact (Spec.map_comp (CommRingCat.ofHom
    (Subalgebra.inclusion (Cameral.invariants_le K h)).toRingHom)
    (CommRingCat.ofHom a.toRingHom)).symm

/-- The endoscopic homomorphism on the disc, obtained by pulling back
the restriction of equivariant maps along the endoscopic arc. -/
def endoscopicTransfer :
    (arcGroup (transferArc (Cameral.invariants_le K h) a) M).toGrp ⟶ (arcGroup a N).toGrp :=
  (Descent.pullbackComparison _ _ _ (transferArc_spec h a) M.toGrp).inv ≫
    (baseChange (Spec.map (CommRingCat.ofHom a.toRingHom))).map (Cameral.transferScheme h e f)

variable [Finite I] [Finite J] [Module.Free ℤ X] [Module.Finite ℤ X]
  [Module.Free ℤ Y] [Module.Finite ℤ Y] [G.IsReduced] [H.IsReduced]
  {b : G.Base} {c : H.Base}

/-- A regular ambient generic point gives an isomorphism on the punctured disc
by the regular-locus transfer criterion. -/
theorem isIso_endoscopicTransfer (hr : CameralTransferRegularStatement.{u,v,w,z})
    (hb : GoodCharacteristic K b) (hc : GoodCharacteristic K c)
    (ha : transferArc (Cameral.invariants_le K h) a (rootDiscriminant K G) ≠ 0) :
    IsIso ((baseChange (Spec.algebraMap (PowerSeries K) (LaurentSeries K))).map
      (endoscopicTransfer h a e f)) := by
  let _ : Algebra (toralInvariants K H) (LaurentSeries K) :=
    Algebra.compHom (LaurentSeries K) a.toRingHom
  let A : Cameral.Test K H := CommAlgCat.of (toralInvariants K H) (LaurentSeries K)
  have hA : Cameral.AmbientRegular h A := by
    change IsUnit (algebraMap (PowerSeries K) (LaurentSeries K)
      (transferArc (Cameral.invariants_le K h) a (rootDiscriminant K G)))
    exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _
      (IsFractionRing.injective (PowerSeries K) (LaurentSeries K))).mpr ha)
  have hm := Cameral.isIso_transferScheme h e f A
    (Cameral.transfer_isIso_of_bijective h hA
      (fun B hB => (hr K I J X Y G H h b c hb hc B hB).2)).2
  have hcomp : Spec.algebraMap (PowerSeries K) (LaurentSeries K) ≫
      Spec.map (CommRingCat.ofHom a.toRingHom) = Spec.algebraMap (toralInvariants K H) A :=
    (Spec.map_comp (CommRingCat.ofHom a.toRingHom)
      (CommRingCat.ofHom (algebraMap (PowerSeries K) (LaurentSeries K)))).symm
  have hi := isIso_iterated_map _ _ _ hcomp _ hm
  rw [endoscopicTransfer, Functor.map_comp]
  exact IsIso.comp_isIso' (by infer_instance) hi

end Langlands.Ngo.Local

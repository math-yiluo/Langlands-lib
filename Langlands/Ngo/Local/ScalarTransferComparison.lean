import Langlands.Ngo.Local.TransferComparison
import Langlands.Ngo.CameralScalarParameter

/-! # Identifying a transfer in common root coordinates over a larger field -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
universe u v w z

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.GroupScheme.Loop

namespace Langlands.Ngo.Local
open Cameral

theorem affineSpecialization {S T : Scheme.{u}} [IsAffine T] (x : T ⟶ S)
    (M : GroupScheme S) [IsAffineHom M.X.hom] : IsAffine ((baseChange x).obj M).X.left := by
  have : IsAffineHom (Limits.pullback.snd M.X.hom x) :=
    MorphismProperty.pullback_snd _ _ ‹IsAffineHom M.X.hom›
  exact isAffine_of_isAffineHom (Limits.pullback.snd M.X.hom x)

variable {k K L : Type u} [Field k] [Field K] [Field L] [Algebra k L] [Algebra K L]
  {I : Type v} {J : Type w} [Finite I] [Finite J]
  {X : Type u} {Y : Type z} [AddCommGroup X] [AddCommGroup Y]
  [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y]
  {G : RootDatum I X Y} {H : RootDatum J X Y} [G.IsReduced] [H.IsReduced]
  (h : IsRootSubdatum G H) {b : G.Base} {c : H.Base}
  (hb : GoodCharacteristic k b) (hc : GoodCharacteristic k c)
  (d : toralInvariants k H →ₐ[k] PowerSeries L)
  {U V : GroupScheme (Spec (CommRingCat.of (PowerSeries K)))} {f : U ⟶ V}
  {A B : GroupScheme (Spec (CommRingCat.of (PowerSeries L)))} {g : A ⟶ B}
  {p : A.affinePointFunctor ≅ (parameterTest d.toRingHom ⋙ transferTest k h) ⋙ rootFunctor k G}
  {q : B.affinePointFunctor ≅ parameterTest d.toRingHom ⋙ rootFunctor k H}
  (w : PointSquare g p q (Functor.whiskerLeft (parameterTest d.toRingHom) (transferRoot k h)))

/-- Ambient root coordinates after extending the ground field, evaluated on
the composite arc over the extension. -/
def ambientScalarRoot (hb : GoodCharacteristic k b) :
    (parameterTest d.toRingHom ⋙ transferTest k h) ⋙ rootFunctor k G ≅
      (arcTest (extendArc d) ⋙ transferTest L h) ⋙ rootFunctor L G :=
  parameterScalarRoot (d.comp (Subalgebra.inclusion (invariants_le k h))).toRingHom
    (transferArc (invariants_le L h) (extendArc d)).toRingHom
    (parameter_transfer _ _ (extendArc_apply d) h) hb

include w in
theorem scalar_transfer :
    PointSquare g (p ≪≫ ambientScalarRoot h d hb) (q ≪≫ arcScalarRoot hc d)
      (Functor.whiskerLeft (arcTest (extendArc d)) (transferRoot L h)) := by
  exact w.change _ _ _ (arcScalarRoot_transfer hc hb h d)

variable [IsAffine A.X.left] [IsAffine B.X.left]
  {M : CommGroupScheme (Spec (CommRingCat.of (toralInvariants L G)))}
  {N : CommGroupScheme (Spec (CommRingCat.of (toralInvariants L H)))}
  [IsAffine M.toGrp.X.left] [IsAffine N.toGrp.X.left]
  (e : affinePointFunctor M.toGrp ≅ rootFunctor L G)
  (e' : affinePointFunctor N.toGrp ≅ rootFunctor L H)

/-- Compare the extended homomorphism in a common frame with the split
endoscopic homomorphism on the extended arc. -/
def splitExtension (hb : GoodCharacteristic k b) (hc : GoodCharacteristic k c)
    (w : PointSquare g p q (Functor.whiskerLeft (parameterTest d.toRingHom) (transferRoot k h)))
    (u : DiscMapExtension f g) :
    DiscMapExtension f (endoscopicTransfer h (extendArc d) e e') := by
  have : IsAffineHom M.toGrp.X.hom := isAffineHom_of_isAffine _
  have : IsAffineHom N.toGrp.X.hom := isAffineHom_of_isAffine _
  have hM : IsAffine (arcGroup (transferArc (invariants_le L h) (extendArc d)) M).toGrp.X.left :=
    affineSpecialization (Spec.map (CommRingCat.ofHom
      (transferArc (invariants_le L h) (extendArc d)).toRingHom)) M.toGrp
  have hN : IsAffine (arcGroup (extendArc d) N).toGrp.X.left :=
    affineSpecialization (Spec.map (CommRingCat.ofHom (extendArc d).toRingHom)) N.toGrp
  exact PointSquare.transport (scalar_transfer h hb hc d w) (arcRootIso_transfer h (extendArc d) e e') u

end Langlands.Ngo.Local

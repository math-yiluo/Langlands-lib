import Langlands.Ngo.Local.EndoscopicTransfer
import Langlands.Ngo.CameralScalarCover

/-! # Affine points of the split transfer on a disc -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 320000
noncomputable section

universe u v w z

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Langlands.GroupScheme
open Langlands.GroupScheme.AffinePointComparison

namespace Langlands.Ngo.Local

variable {K : Type u} [Field K] {I : Type v} {J : Type w} {X : Type u} {Y : Type z}
  [AddCommGroup X] [AddCommGroup Y] {G : RootDatum I X Y} {H : RootDatum J X Y}

section Arc

variable (a : toralInvariants K G →ₐ[K] PowerSeries K)
  {M : CommGroupScheme (Spec (CommRingCat.of (toralInvariants K G)))}

/-- Evaluate an invariant on a test algebra by first restricting it to the arc. -/
abbrev arcTest : CommAlgCat.{u} (CommRingCat.of (PowerSeries K)) ⥤ Cameral.Test K G :=
  Cameral.parameterTest a.toRingHom

/-- The root realization over the whole arc, including nonreduced affine tests. -/
def arcRootIso (e : affinePointFunctor M.toGrp ≅ Cameral.rootFunctor K G) :
    affinePointFunctor (arcGroup a M).toGrp ≅ arcTest a ⋙ Cameral.rootFunctor K G :=
  letI := a.toRingHom.toAlgebra
  scalarIso (PowerSeries K) M.toGrp ≪≫ Functor.isoWhiskerLeft (arcTest a) e

end Arc

variable (h : IsRootSubdatum G H) (a : toralInvariants K H →ₐ[K] PowerSeries K)
  {M : CommGroupScheme (Spec (CommRingCat.of (toralInvariants K G)))}
  {N : CommGroupScheme (Spec (CommRingCat.of (toralInvariants K H)))}
  [IsAffine M.toGrp.X.left] [IsAffine N.toGrp.X.left]
  (e : affinePointFunctor M.toGrp ≅ Cameral.rootFunctor K G)
  (f : affinePointFunctor N.toGrp ≅ Cameral.rootFunctor K H)

open Cameral

/-- A morphism of group schemes in two functorial systems of coordinates. -/
def PointSquare {R : CommRingCat.{u}} {A B : GroupScheme (Spec R)}
    {F U : CommAlgCat.{u} R ⥤ GrpCat.{u}} (g : A ⟶ B)
    (p : A.affinePointFunctor ≅ F) (q : B.affinePointFunctor ≅ U) (m : F ⟶ U) : Prop :=
  ∀ (T : CommAlgCat.{u} R) (x : A.affinePoints T),
    q.hom.app T (x ≫ g.hom.hom) = m.app T (p.hom.app T x)

private theorem transfer_point : PointSquare (transferScheme h e f)
    (transferPullbackIso h M.toGrp ≪≫ Functor.isoWhiskerLeft (transferTest K h) e)
    f (transferRoot K h) := by
  intro T x
  refine (congrArg (f.hom.app T) (isTransfer_transferScheme h e f T x)).trans ?_
  have hT := NatTrans.congr_app (transferOnPoints_comp h e f) T
  have hx := ConcreteCategory.congr_hom hT x
  exact hx

local notation "uG" => Over.Hom.left (transferBase K h)
local notation "uH" => Spec.map (CommRingCat.ofHom a.toRingHom)
local notation "aG" => transferArc (invariants_le K h) a
local notation "uA" => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom aG))

private theorem arcComp : uH ≫ uG = uA :=
  (Spec.map_comp (CommRingCat.ofHom (Subalgebra.inclusion (invariants_le K h)).toRingHom)
    (CommRingCat.ofHom a.toRingHom)).symm

private def pointsOfIso {R : CommRingCat.{u}} {A B : GroupScheme (Spec R)} (j : A ≅ B) :
    A.affinePointFunctor ≅ B.affinePointFunctor :=
  Functor.isoWhiskerLeft (algSpec R).rightOp (yonedaGrp.mapIso j)

section Restriction

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {A B : GroupScheme (Spec (CommRingCat.of R))}
  {D : GroupScheme (Spec (CommRingCat.of S))}
  {F U : CommAlgCat.{u} (CommRingCat.of R) ⥤ GrpCat.{u}}

private def restrictIso (j : D ≅ (baseChange (Spec.algebraMap R S)).obj A)
    (p : A.affinePointFunctor ≅ F) :
    D.affinePointFunctor ≅ AffineWeil.restrictScalars R S ⋙ F :=
  pointsOfIso j ≪≫ scalarIso S A ≪≫ Functor.isoWhiskerLeft (AffineWeil.restrictScalars R S) p

private theorem restrict_commutes (j : D ≅ (baseChange (Spec.algebraMap R S)).obj A)
    (p : A.affinePointFunctor ≅ F) (q : B.affinePointFunctor ≅ U) (g : A ⟶ B) (m : F ⟶ U)
    (hg : PointSquare g p q m) :
    PointSquare (j.hom ≫ (baseChange (Spec.algebraMap R S)).map g) (restrictIso j p)
      (scalarIso S B ≪≫ Functor.isoWhiskerLeft (AffineWeil.restrictScalars R S) q)
      (Functor.whiskerLeft (AffineWeil.restrictScalars R S) m) := by
  intro T x
  rw [Grp.comp_hom_hom, ← Category.assoc]
  refine (congrArg (q.hom.app ((AffineWeil.restrictScalars R S).obj T))
    (scalarIso_comp S g T (x ≫ j.hom.hom.hom))).trans ?_
  exact hg _ _

end Restriction

/-- On the ambient side, restrict first to the endoscopic base and then to the arc.
This order uses the same pullback comparison as the transfer homomorphism. -/
def transferArcRootIso (e : affinePointFunctor M.toGrp ≅ rootFunctor K G) :
    affinePointFunctor (arcGroup aG M).toGrp ≅
      (arcTest a ⋙ transferTest K h) ⋙ rootFunctor K G := by
  letI := a.toRingHom.toAlgebra
  exact restrictIso (Descent.pullbackComparison uG uH uA (arcComp h a) M.toGrp).symm
    (transferPullbackIso h M.toGrp ≪≫ Functor.isoWhiskerLeft (transferTest K h) e)

set_option maxHeartbeats 120000 in
/-- The specialization of endoscopic transfer is restriction of equivariant
maps to the endoscopic cover on every algebra over the disc. -/
theorem arcRootIso_transfer : PointSquare (endoscopicTransfer h a e f)
    (transferArcRootIso h a e) (arcRootIso a f) (Functor.whiskerLeft (arcTest a) (transferRoot K h)) := by
  let := a.toRingHom.toAlgebra
  have hr := restrict_commutes (R := toralInvariants K H) (S := PowerSeries K)
    (Descent.pullbackComparison uG uH uA (arcComp h a) M.toGrp).symm
    (transferPullbackIso h M.toGrp ≪≫ Functor.isoWhiskerLeft (transferTest K h) e) f
    (transferScheme h e f) (transferRoot K h) (transfer_point h e f)
  exact hr

end Langlands.Ngo.Local

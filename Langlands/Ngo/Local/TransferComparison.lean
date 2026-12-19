import Langlands.Ngo.Local.EndoscopicTransferPoints
import Langlands.GroupScheme.Loop.ParameterMap

/-! # Comparing disc homomorphisms through affine tests -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.GroupScheme.Loop
open Langlands.GroupScheme.AffinePointComparison

namespace Langlands.Ngo.Local.PointSquare

section Affine

variable {R : CommRingCat.{u}} {A B C D : GroupScheme (Spec R)}
    {F U F' U' : CommAlgCat.{u} R ⥤ GrpCat.{u}} {g : A ⟶ B} {g' : C ⟶ D}
    {p : A.affinePointFunctor ≅ F} {q : B.affinePointFunctor ≅ U} {m : F ⟶ U}
    {p' : C.affinePointFunctor ≅ F} {q' : D.affinePointFunctor ≅ U}

/-- Change both coordinates by a commutative square on tests. -/
theorem change (w : PointSquare g p q m) (i : F ≅ F') (j : U ≅ U') (m' : F' ⟶ U')
    (h : ∀ (T : CommAlgCat.{u} R) (x : F.obj T),
      j.hom.app T (m.app T x) = m'.app T (i.hom.app T x)) :
    PointSquare g (p ≪≫ i) (q ≪≫ j) m' := by
  intro T x
  exact (congrArg (j.hom.app T) (w T x)).trans (h T (p.hom.app T x))

variable [IsAffine A.X.left] [IsAffine B.X.left] [IsAffine C.X.left] [IsAffine D.X.left]

/-- The comparison of two affine groups in the same coordinates. -/
def comparison (p : A.affinePointFunctor ≅ F) (p' : C.affinePointFunctor ≅ F) : A ≅ C :=
  iso (p ≪≫ p'.symm)

theorem comparison_apply (T : CommAlgCat.{u} R) (x : A.affinePoints T) :
    p'.hom.app T (x ≫ (comparison p p').hom.hom.hom) = p.hom.app T x := by
  rw [comparison, iso_hom_points]
  exact ConcreteCategory.congr_hom (p'.inv_hom_id_app T) (p.hom.app T x)

/-- Two realizations of the same transformation give a commutative square of
actual group schemes. -/
theorem comm (w : PointSquare g p q m) (w' : PointSquare g' p' q' m) :
    g ≫ (comparison q q').hom = (comparison p p').hom ≫ g' := by
  apply AffinePointComparison.hom_ext A
  intro T x
  rw [Grp.comp_hom_hom, Grp.comp_hom_hom, ← Category.assoc, ← Category.assoc]
  apply (ConcreteCategory.bijective_of_isIso (q'.hom.app T)).1
  rw [comparison_apply, w T, w' T, comparison_apply]

end Affine

variable {K L : Type u} [Field K] [Field L] [Algebra K L]
    {G H : GroupScheme (Spec (CommRingCat.of (PowerSeries K)))}
    {A B C D : GroupScheme (Spec (CommRingCat.of (PowerSeries L)))}
    {F U : CommAlgCat.{u} (CommRingCat.of (PowerSeries L)) ⥤ GrpCat.{u}}
    {f : G ⟶ H} {g : A ⟶ B} {g' : C ⟶ D}
    {p : A.affinePointFunctor ≅ F} {q : B.affinePointFunctor ≅ U} {m : F ⟶ U}
    {p' : C.affinePointFunctor ≅ F} {q' : D.affinePointFunctor ≅ U}
    [IsAffine A.X.left] [IsAffine B.X.left] [IsAffine C.X.left] [IsAffine D.X.left]

/-- Reidentify a coefficient extension by comparing its effects in common
coordinates on all affine tests. -/
def transport (w : PointSquare g p q m) (w' : PointSquare g' p' q' m)
    (d : DiscMapExtension f g) : DiscMapExtension f g' :=
  d.transport (comparison p p') (comparison q q') (w.comm w')

end Langlands.Ngo.Local.PointSquare

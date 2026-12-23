import Langlands.Endoscopy.Weighted.FacetMotion
import Langlands.Endoscopy.Weighted.FacetRestriction
import Langlands.GroupScheme.Rational.SplitTorusRationalDetection
import Langlands.GroupScheme.Rational.MaximalSplitTorusSubgroup
import Langlands.GroupScheme.AlgebraicGaloisPointDescent
import Langlands.LocalField.ValuativeInfinite

/-! # Passing a maximal split apartment to a chart restriction -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel CategoryTheory.MonObj

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 150000

variable {F : Type u} [Field F]
  {G H : GroupScheme (Spec (CommRingCat.of F))}

local notation "Ω" => SeparableClosure F

/-- Extend a rational section to a point over the separable closure. -/
def geometricSection (G : GroupScheme (Spec (CommRingCat.of F))) :
    rationalPoints G →* GeometricLie.Points Ω G :=
  (GaloisPoint.extend F Ω G).comp (AffineWeil.sectionsCoeffEquiv F G).toMonoidHom

theorem geometricSection_map (j : H ⟶ G) (x : rationalPoints H) :
    geometricSection G (rationalPoints.map j x) = geometricSection H x ≫ j.hom.hom := by
  have he : AffineWeil.sectionsCoeffEquiv F G (rationalPoints.map j x) =
      AffineWeil.sectionsCoeffEquiv F H x ≫ j.hom.hom := by
    exact (Category.assoc (ringTestSelfIso F).hom x j.hom.hom).symm
  change GaloisPoint.extend F Ω G (AffineWeil.sectionsCoeffEquiv F G _) =
    GaloisPoint.extend F Ω H (AffineWeil.sectionsCoeffEquiv F H x) ≫ _
  rw [he, GaloisPoint.extend, GaloisPoint.extend, affinePointMap_apply, affinePointMap_apply,
    Category.assoc]

/-- A geometric lift through a closed embedding of a rational point is rational. -/
theorem mem_range_of_geometricSection [IsAffine G.X.left] [IsAffine H.X.left]
    [LocallyOfFiniteType H.X.hom] {j : H ⟶ G} (hj : IsClosedSubgroup j) (x : rationalPoints G)
    (b : GeometricLie.Points Ω H) (hb : b ≫ j.hom.hom = geometricSection G x) :
    x ∈ (rationalPoints.map j).range := by
  have : Mono j.hom.hom := hj.mono_overHom
  have hf : b ∈ (GaloisPoint.extend F Ω H).range := by
    apply (GaloisPoint.mem_range_extend_iff_algebraic F Ω H b).mpr
    intro σ
    apply (cancel_mono j.hom.hom).mp
    change GaloisPoint.conjugate F Ω H σ b ≫ j.hom.hom = b ≫ j.hom.hom
    rw [GaloisPoint.conjugate, affinePointMap_apply, Category.assoc, hb]
    exact GaloisPoint.conjugate_extend F Ω G σ (AffineWeil.sectionsCoeffEquiv F G x)
  obtain ⟨y,hy⟩ := hf
  let z := (AffineWeil.sectionsCoeffEquiv F H).symm y
  have hz : geometricSection H z = b := by
    change GaloisPoint.extend F Ω H (AffineWeil.sectionsCoeffEquiv F H z) = _
    rw [show AffineWeil.sectionsCoeffEquiv F H z = y from MulEquiv.apply_symm_apply _ _]
    exact hy
  refine ⟨z, ?_⟩
  apply (GaloisPoint.extend_injective F Ω G).comp (AffineWeil.sectionsCoeffEquiv F G).injective
  change geometricSection G (rationalPoints.map j z) = geometricSection G x
  rw [geometricSection_map, hz, hb]

variable {D : BasedDatum.{i,x,y}} {R S : Set D.I} {k : Type r} [Field k] [Finite k]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {M : Chart S P}

/-- A chart retaining the geometric torus retains any maximal split torus
it contains, which is still maximal in the subgroup. -/
theorem Chart.Restricts.maxApartment {h : S ⊆ R} {j : M.G ⟶ C.G}
    (hj : C.Restricts M h j) (hc : C.MaxApartment) : M.MaxApartment := by
  obtain ⟨T,ha,a,hm,ht⟩ := hc
  have : Infinite F := LocalField.infinite_of_isNonarchimedeanLocalField F
  have : IsClosedImmersion j.hom.hom.left := hj.closed
  have : Mono j.hom.hom := hj.closed.mono_overHom
  obtain ⟨l,hl⟩ := hm.1.1.exists_factor_of_kpoints j.hom.hom a.hom.hom (by
    intro x
    obtain ⟨b,hb⟩ := ht (geometricSection T.toGrp x)
    obtain ⟨c,hc,_⟩ := hj.torus b
    exact mem_range_of_geometricSection hj.closed (rationalPoints.map a x) (M.point c)
      (hc.trans (hb.symm.trans (geometricSection_map a x).symm)))
  have : IsMonHom l :=
    { one_hom := by
        apply (cancel_mono j.hom.hom).mp
        rw [Category.assoc, hl, IsMonHom.one_hom, IsMonHom.one_hom]
      mul_hom := by
        apply (cancel_mono j.hom.hom).mp
        rw [Category.assoc, hl, IsMonHom.mul_hom, Category.assoc, IsMonHom.mul_hom,
          CategoryTheory.MonoidalCategory.tensorHom_comp_tensorHom_assoc, hl] }
  let a' : T.toGrp ⟶ M.G := Grp.homMk l
  have he : a' ≫ j = a := Grp.hom_ext _ _ hl
  refine ⟨T,ha,a',IsMaximalSplitTorus.of_comp hj.closed (by rwa [he]), ?_⟩
  intro x
  obtain ⟨b,hb⟩ := ht x
  obtain ⟨c,hc,_⟩ := hj.torus b
  refine ⟨c, (cancel_mono j.hom.hom).mp ?_⟩
  change (x ≫ l) ≫ j.hom.hom = _
  rw [Category.assoc, hl, hb, hc]

end Langlands.Endoscopy.Weighted.Facet

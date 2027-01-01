import Langlands.Endoscopy.Weighted.FacetApartmentRestriction

/-! # Lifting a maximal split torus of the chart apartment to a restriction -/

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

variable {D : BasedDatum.{i,x,y}} {R S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {M : Chart S P}

local notation "Ω" => SeparableClosure F

/-- A maximal split torus of the ambient chart apartment factors through a
chart restriction, as a maximal split torus of the subgroup in its chart
apartment. -/
theorem Chart.Restricts.exists_torusLift {h : S ⊆ R} {j : M.G ⟶ C.G}
    (hj : C.Restricts M h j) {T : CommGroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom T.toGrp.X.hom] {a : T.toGrp ⟶ C.G} (hm : IsMaximalSplitTorus a)
    (ht : ∀ s : GeometricLie.Points Ω T.toGrp, ∃ b, s ≫ a.hom.hom = C.point b) :
    ∃ a' : T.toGrp ⟶ M.G, a' ≫ j = a ∧ IsMaximalSplitTorus a' ∧
      ∀ s : GeometricLie.Points Ω T.toGrp, ∃ b, s ≫ a'.hom.hom = M.point b := by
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
  refine ⟨a', he, IsMaximalSplitTorus.of_comp hj.closed (by rwa [he]), ?_⟩
  intro x
  obtain ⟨b,hb⟩ := ht x
  obtain ⟨c,hc,_⟩ := hj.torus b
  refine ⟨c, (cancel_mono j.hom.hom).mp ?_⟩
  change (x ≫ l) ≫ j.hom.hom = _
  rw [Category.assoc, hl, hb, hc]

end Langlands.Endoscopy.Weighted.Facet

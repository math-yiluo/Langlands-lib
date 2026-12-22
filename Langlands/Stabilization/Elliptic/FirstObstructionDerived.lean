import Langlands.Stabilization.Elliptic.FirstObstructionPoints
import Langlands.GroupScheme.LocalGroupIsoBaseChangeRecovery
import Langlands.GroupScheme.Derived.FieldBaseChangeAssembly
import Langlands.GroupScheme.Derived.Functoriality
import Langlands.GroupScheme.Derived.BaseChangeElementary

/-! # Local isomorphisms preserve derived subgroups on points -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.GroupScheme.LocalGroupIso

variable {S : Scheme.{u}} {G H D E : GroupScheme S} {U : Over S}

/-- A test scheme with a map to `U`, viewed as a test scheme over the base of `U`. -/
def overBaseIso {Z : Over S} (a : Z ⟶ U) : Z ≅ (Over.map U.hom).obj (Over.mk a.left) :=
  Over.isoMk (Iso.refl Z.left) (by simp)

theorem overBaseIso_hom_comp {Z : Over S} (a : Z ⟶ U) :
    (overBaseIso a).hom ≫ baseChangeTestPoint (Over.mk a.left) = a := by
  ext
  simp [overBaseIso, baseChangeTestPoint]

theorem exists_comp_eq_iff_of_iso {Z Z' : Over S} (t : Z ≅ Z') (f : D ⟶ G) (w : Z' ⟶ G.X) :
    (∃ v : Z' ⟶ D.X, v ≫ f.hom.hom = w) ↔ ∃ v : Z ⟶ D.X, v ≫ f.hom.hom = t.hom ≫ w :=
  ⟨fun ⟨v, hv⟩ => ⟨t.hom ≫ v, by rw [Category.assoc, hv]⟩,
    fun ⟨v, hv⟩ => ⟨t.inv ≫ v, by rw [Category.assoc, hv, Iso.inv_hom_id_assoc]⟩⟩

/-- If the base change of a local isomorphism pulls the range of `d'` back to the range of `d`,
then on every test scheme it carries points of the range of `d` exactly onto points of the range
of `d'`. -/
theorem exists_comp_eq_iff (e : LocalGroupIso G H U) (d : D ⟶ G) (d' : E ⟶ H)
    (h : (SubgroupFunctor.range ((GroupScheme.baseChange U.hom).map d')).comap
        e.toBaseChangeIso.hom = SubgroupFunctor.range ((GroupScheme.baseChange U.hom).map d))
    {Z : Over S} (a : Z ⟶ U) (w : Z ⟶ G.X) :
    (∃ v : Z ⟶ D.X, v ≫ d.hom.hom = w) ↔ ∃ v : Z ⟶ E.X, v ≫ d'.hom.hom = e.toFun a w := by
  have key : ∀ (T : Over U.left) (w : (Over.map U.hom).obj T ⟶ G.X),
      (∃ v : _ ⟶ D.X, v ≫ d.hom.hom = w) ↔
        ∃ v : _ ⟶ E.X, v ≫ d'.hom.hom = e.toFun (baseChangeTestPoint T) w := by
    intro T w
    obtain ⟨x, rfl⟩ := (baseChangePointsEquiv U.hom G T).surjective w
    have h1 : x ∈ (SubgroupFunctor.range ((GroupScheme.baseChange U.hom).map d)).carrier T ↔
        baseChangePointsEquiv U.hom G T x ∈ (SubgroupFunctor.range d).carrier _ := by
      rw [SubgroupFunctor.range_baseChangeHom, SubgroupFunctor.mem_baseChange]
    have h2 : x ∈ ((SubgroupFunctor.range ((GroupScheme.baseChange U.hom).map d')).comap
        e.toBaseChangeIso.hom).carrier T ↔
        e.toFun (baseChangeTestPoint T) (baseChangePointsEquiv U.hom G T x) ∈
          (SubgroupFunctor.range d').carrier _ := by
      change x ≫ e.toBaseChangeIso.hom.hom.hom ∈
        (SubgroupFunctor.range ((GroupScheme.baseChange U.hom).map d')).carrier T ↔ _
      rw [SubgroupFunctor.range_baseChangeHom, SubgroupFunctor.mem_baseChange,
        toBaseChangeIso_hom_points]
    rw [h] at h2
    exact h1.symm.trans h2
  have ha : a = (overBaseIso a).hom ≫ baseChangeTestPoint (Over.mk a.left) :=
    (overBaseIso_hom_comp a).symm
  have hw : e.toFun a w = (overBaseIso a).hom ≫
      e.toFun (baseChangeTestPoint (Over.mk a.left)) ((overBaseIso a).inv ≫ w) := by
    rw [← e.naturality, ← ha, Iso.hom_inv_id_assoc]
  rw [hw, ← exists_comp_eq_iff_of_iso, ← key]
  have hw' : w = (overBaseIso a).hom ≫ (overBaseIso a).inv ≫ w := by
    rw [Iso.hom_inv_id_assoc]
  conv_lhs => rw [hw']
  rw [← exists_comp_eq_iff_of_iso]

/-- Over a field, a local isomorphism of affine group schemes carries the points of the derived
subgroup onto the points of the derived subgroup, on every test scheme over `U`. -/
theorem exists_comp_eq_iff_of_isDerivedSubgroup {k : Type u} [Field k]
    {G H D E : GroupScheme (Spec (CommRingCat.of k))} {U : Over (Spec (CommRingCat.of k))}
    [IsAffineHom U.hom] [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    (e : LocalGroupIso G H U) {d : D ⟶ G} {d' : E ⟶ H} (hd : IsDerivedSubgroup d)
    (hd' : IsDerivedSubgroup d') {Z : Over (Spec (CommRingCat.of k))} (a : Z ⟶ U)
    (w : Z ⟶ G.X) :
    (∃ v : Z ⟶ D.X, v ≫ d.hom.hom = w) ↔ ∃ v : Z ⟶ E.X, v ≫ d'.hom.hom = e.toFun a w :=
  e.exists_comp_eq_iff d d' (by
    rw [(hd'.baseChange_of_eq U.hom (derivedSubgroup_baseChange_eq_of_field U.hom H)).2,
      derivedSubgroup_comap_iso,
      (hd.baseChange_of_eq U.hom (derivedSubgroup_baseChange_eq_of_field U.hom G)).2]) a w

end Langlands.GroupScheme.LocalGroupIso

namespace Langlands.Stabilization.Elliptic.RegularDatum

open GroupScheme GroupScheme.AlgebraicFundamentalGroup Global

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  (r : RegularDatum F G)

local notation "K" => AlgebraicClosure F

/-- On every test scheme over `F̄`, `ψ` carries the points of the derived subgroup of `G₀` onto
the points of the image of `d`. -/
theorem exists_derived_iff (hG : IsConnectedReductive G) (hd : IsDerivedSubgroup r.d)
    {Z : Over (Spec (CommRingCat.of F))}
    (a : Z ⟶ (algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F K))) (w : Z ⟶ r.G₀.X) :
    (∃ v : Z ⟶ r.a.derived.X, v ≫ r.a.derivedInclusion.hom.hom = w) ↔
      ∃ v : Z ⟶ r.D.X, v ≫ r.d.hom.hom = r.ψ.toFun a w := by
  have := r.a.isCover.isConnectedReductive.isAffineHom
  have := hG.isAffineHom
  exact r.ψ.exists_comp_eq_iff_of_isDerivedSubgroup r.a.isCover.isDerivedSubgroup hd a w

/-- A point of the image of `d` that lies in `ψ` of the maximal torus comes from the simply
connected torus. -/
theorem exists_scTorus (hsc : IsSimplyConnected r.a.derived) (hG : IsConnectedReductive G)
    (hd : IsDerivedSubgroup r.d) {Z : Over (Spec (CommRingCat.of F))}
    (a : Z ⟶ (algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F K)))
    (p : Z ⟶ r.a.torus.toGrp.X) (v : Z ⟶ r.D.X)
    (h : v ≫ r.d.hom.hom = r.ψ.toFun a (p ≫ r.a.inclusion.hom.hom)) :
    ∃ s : Z ⟶ r.a.scTorus.toGrp.X, s ≫ (subgroupIntersectionSnd
      (r.a.covering ≫ r.a.derivedInclusion) r.a.inclusion).hom.hom = p := by
  obtain ⟨v₀, hv₀⟩ := (r.exists_derived_iff hG hd a _).2 ⟨v, h⟩
  have := r.isIso_covering hsc
  have hc : (v₀ ≫ (inv r.a.covering).hom.hom) ≫
      (r.a.covering ≫ r.a.derivedInclusion).hom.hom = p ≫ r.a.inclusion.hom.hom := by
    rw [Grp.comp_hom_hom, Category.assoc, ← Category.assoc (inv r.a.covering).hom.hom,
      ← Grp.comp_hom_hom, IsIso.inv_hom_id, Grp.id_hom_hom, Category.id_comp, hv₀]
  exact ⟨(subgroupIntersection_isPullback _ _).lift _ p hc,
    (subgroupIntersection_isPullback _ _).lift_snd _ _ _⟩

/-- Points of the simply connected torus land in the image of `d` under `ψ`. -/
theorem exists_derived_of_scTorus (hG : IsConnectedReductive G) (hd : IsDerivedSubgroup r.d)
    {Z : Over (Spec (CommRingCat.of F))}
    (a : Z ⟶ (algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F K)))
    (s : Z ⟶ r.a.scTorus.toGrp.X) :
    ∃ v : Z ⟶ r.D.X, v ≫ r.d.hom.hom = r.ψ.toFun a ((s ≫ (subgroupIntersectionSnd
      (r.a.covering ≫ r.a.derivedInclusion) r.a.inclusion).hom.hom) ≫
        r.a.inclusion.hom.hom) := by
  refine (r.exists_derived_iff hG hd a _).1
    ⟨(s ≫ (subgroupIntersectionFst _ _).hom.hom) ≫ r.a.covering.hom.hom, ?_⟩
  have hw := (subgroupIntersection_isPullback
    (r.a.covering ≫ r.a.derivedInclusion) r.a.inclusion).w
  rw [Grp.comp_hom_hom] at hw
  simp only [Category.assoc]
  rw [hw]

end Langlands.Stabilization.Elliptic.RegularDatum

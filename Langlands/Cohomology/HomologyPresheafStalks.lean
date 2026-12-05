import Langlands.Cohomology.DerivedComparison
import Langlands.Cohomology.TopologicalDerivedSections
import Langlands.Topology.FiniteLocallyConstantSheaf
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.Sheafify

/-! # Homology sheaves of complexes of sheaves read on sections over a basis -/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Topology

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Cohomology.HomologyPresheaf

open Langlands.Cohomology.TopologicalDerivedSections

variable {B : TopCat.{u}} {R : Type u} [CommRing R]

section Germ

variable (P : B.Presheaf (ModuleCat.{u} R))

/-- If every point `y` of an open `W` has arbitrarily small open neighbourhoods `W' ≤ W` for
which restriction from `W` to `W'` is bijective, then the germ maps from `W` are bijective at
every point of `W`. -/
theorem bijective_germ_of_bijective_map {W : Opens B}
    (h : ∀ y ∈ W, ∀ U : Opens B, y ∈ U →
      ∃ (W' : Opens B) (i : W' ⟶ W), y ∈ W' ∧ W' ≤ U ∧ Function.Bijective (P.map i.op))
    (y : B) (hy : y ∈ W) : Function.Bijective (P.germ W y hy) := by
  constructor
  · intro s t hst
    obtain ⟨W₀, hW₀, iU, iV, hUV⟩ := P.germ_eq y hy hy s t hst
    obtain ⟨W', i, hyW', hW'U, hbij⟩ := h y hy W₀ hW₀
    apply hbij.1
    have hi : i = homOfLE hW'U ≫ iU := Subsingleton.elim _ _
    have hi' : i = homOfLE hW'U ≫ iV := Subsingleton.elim _ _
    calc P.map i.op s = P.map (homOfLE hW'U).op (P.map iU.op s) := by
          rw [hi, op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
      _ = P.map (homOfLE hW'U).op (P.map iV.op t) := by rw [hUV]
      _ = P.map i.op t := by
          rw [hi', op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
  · intro t
    obtain ⟨U, hUW, hyU, s, hs⟩ := P.exists_le_germ_eq t hy
    obtain ⟨W', i, hyW', hW'U, hbij⟩ := h y hy U hyU
    obtain ⟨x, hx⟩ := hbij.2 (P.map (homOfLE hW'U).op s)
    refine ⟨x, ?_⟩
    rw [← hs, ← P.germ_res_apply i y hyW' x, hx, P.germ_res_apply]

end Germ

section Sheafify

variable (P : B.Presheaf (ModuleCat.{u} R))

local notation "J" => Opens.grothendieckTopology B

/-- If the germ maps of a presheaf from suitable open neighbourhoods with finite sections are
bijective, its sheafification is finite locally constant. -/
theorem isFiniteLocallyConstant_presheafToSheaf
    (h : ∀ t : B, ∃ (W : Opens B) (_ : t ∈ W), Finite (P.obj (op W)) ∧
      ∀ y (hy : y ∈ W), Function.Bijective (P.germ W y hy)) :
    TopCat.Sheaf.IsFiniteLocallyConstant ((presheafToSheaf J (ModuleCat.{u} R)).obj P) := by
  intro t
  obtain ⟨W, hW, hfin, hgerm⟩ := h t
  refine ⟨W, hW, P.obj (op W), hfin, (toSheafify J P).app (op W), fun y hy => ?_⟩
  have hiso := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso y (ModuleCat.{u} R) P
  have e : (toSheafify J P).app (op W) ≫
      TopCat.Presheaf.germ ((presheafToSheaf J (ModuleCat.{u} R)).obj P).obj W y hy =
      P.germ W y hy ≫ (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) y).map (toSheafify J P) :=
    (TopCat.Presheaf.stalkFunctor_map_germ W y hy (toSheafify J P)).symm
  rw [e, ConcreteCategory.coe_comp]
  exact (ConcreteCategory.bijective_of_isIso _).comp (hgerm y hy)

/-- If the germ maps of a presheaf from suitable open neighbourhoods with zero sections are
bijective, its sheafification is zero. -/
theorem isZero_presheafToSheaf
    (h : ∀ t : B, ∃ (W : Opens B) (hW : t ∈ W), IsZero (P.obj (op W)) ∧
      Function.Bijective (P.germ W t hW)) :
    IsZero ((presheafToSheaf J (ModuleCat.{u} R)).obj P) := by
  rw [TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero]
  intro t
  obtain ⟨W, hW, hzero, hgerm⟩ := h t
  have hiso := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso t (ModuleCat.{u} R) P
  have hP : IsZero ((TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) t).obj P) := by
    have := ModuleCat.subsingleton_of_isZero hzero
    have : Subsingleton ((TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) t).obj P) :=
      ⟨fun a b => by
        obtain ⟨x, rfl⟩ := hgerm.2 a
        obtain ⟨y, rfl⟩ := hgerm.2 b
        rw [Subsingleton.elim x y]⟩
    exact ModuleCat.isZero_of_subsingleton _
  exact hP.of_iso (asIso ((TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) t).map
    (toSheafify J P))).symm

end Sheafify

/-- Finite local constancy is invariant under isomorphism. -/
theorem _root_.TopCat.Sheaf.IsFiniteLocallyConstant.of_iso {G G' : B.Sheaf (ModuleCat.{u} R)}
    (e : G ≅ G') (hG : TopCat.Sheaf.IsFiniteLocallyConstant G) :
    TopCat.Sheaf.IsFiniteLocallyConstant G' := by
  intro t
  obtain ⟨V, hV, N, hN, φ, hφ⟩ := hG t
  refine ⟨V, hV, N, hN, φ ≫ e.hom.hom.app (op V), fun y hy => ?_⟩
  have hiso : IsIso ((TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) y).map e.hom.hom) :=
    inferInstance
  have h : (φ ≫ e.hom.hom.app (op V)) ≫ G'.presheaf.germ V y hy =
      (φ ≫ G.presheaf.germ V y hy) ≫
        (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) y).map e.hom.hom := by
    rw [Category.assoc, Category.assoc, TopCat.Presheaf.stalkFunctor_map_germ]
  rw [h, ConcreteCategory.coe_comp]
  exact (ConcreteCategory.bijective_of_isIso _).comp (hφ y hy)

section Complex

variable (R) (K : CochainComplex (ModuleSheaf B R) ℕ)

/-- Sections over an open subset. -/
abbrev sectionsOver (W : Opens B) : ModuleSheaf B R ⥤ ModuleCat.{u} R :=
  TopCat.Sheaf.forget (ModuleCat.{u} R) B ⋙ (evaluation (Opens B)ᵒᵖ (ModuleCat.{u} R)).obj (op W)

instance (W : Opens B) : (sectionsOver R W).Additive where
  map_add {_ _ _ _} := rfl

/-- Restriction of sections along an inclusion of open subsets. -/
def sectionsRestriction {W W' : Opens B} (i : W' ⟶ W) : sectionsOver R W ⟶ sectionsOver R W' :=
  Functor.whiskerLeft (TopCat.Sheaf.forget (ModuleCat.{u} R) B)
    ((evaluation (Opens B)ᵒᵖ (ModuleCat.{u} R)).map i.op)

/-- The complex of underlying presheaves. -/
abbrev presheafComplex : CochainComplex (B.Presheaf (ModuleCat.{u} R)) ℕ :=
  ((TopCat.Sheaf.forget (ModuleCat.{u} R) B).mapHomologicalComplex _).obj K

/-- The presheaf of cohomology of sections: its value on an open `W` is the cohomology of the
sections of the complex over `W`. -/
abbrev homologyPresheaf (q : ℕ) : B.Presheaf (ModuleCat.{u} R) :=
  (presheafComplex R K).homology q

/-- The value of the cohomology presheaf on `W` is the cohomology of the sections over `W`. -/
def homologyPresheafObjIso (q : ℕ) (W : Opens B) :
    (homologyPresheaf R K q).obj (op W) ≅
      (((sectionsOver R W).mapHomologicalComplex _).obj K).homology q :=
  (DerivedComparison.mapHomologyIso ((evaluation (Opens B)ᵒᵖ (ModuleCat.{u} R)).obj (op W))
    (presheafComplex R K) q).symm

/-- The restriction maps of the cohomology presheaf are induced by restriction of sections. -/
theorem homologyPresheafObjIso_naturality (q : ℕ) {W W' : Opens B} (i : W' ⟶ W) :
    (homologyPresheaf R K q).map i.op ≫ (homologyPresheafObjIso R K q W').hom =
      (homologyPresheafObjIso R K q W).hom ≫
        HomologicalComplex.homologyMap
          ((NatTrans.mapHomologicalComplex (sectionsRestriction R i) _).app K) q := by
  change ((evaluation (Opens B)ᵒᵖ (ModuleCat.{u} R)).map i.op).app
    ((presheafComplex R K).sc q).homology ≫ _ = _
  rw [NatTrans.app_homology]
  simp only [homologyPresheafObjIso, DerivedComparison.mapHomologyIso, Iso.symm_hom,
    Category.assoc]
  congr 1
  erw [Iso.hom_inv_id, Category.comp_id]
  rfl

/-- Sheafifying the cohomology presheaf gives the cohomology sheaf of the complex. -/
def sheafifyHomologyPresheafIso (q : ℕ) :
    (presheafToSheaf (Opens.grothendieckTopology B) (ModuleCat.{u} R)).obj
        (homologyPresheaf R K q) ≅ K.homology q :=
  (DerivedComparison.mapHomologyIso
      (presheafToSheaf (Opens.grothendieckTopology B) (ModuleCat.{u} R))
      (presheafComplex R K) q).symm ≪≫
    (HomologicalComplex.homologyFunctor _ _ q).mapIso
      (HomologicalComplex.Hom.isoOfComponents
        (fun n => asIso ((sheafificationAdjunction (Opens.grothendieckTopology B)
          (ModuleCat.{u} R)).counit.app (K.X n)))
        (fun n m _ => ((sheafificationAdjunction (Opens.grothendieckTopology B)
          (ModuleCat.{u} R)).counit.naturality (K.d n m)).symm))

end Complex

end Langlands.Cohomology.HomologyPresheaf

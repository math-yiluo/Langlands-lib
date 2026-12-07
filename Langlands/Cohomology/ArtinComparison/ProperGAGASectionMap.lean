import Langlands.Cohomology.ArtinComparison.ProperGAGAAlgebraization
import Langlands.Cohomology.ArtinComparison.ComplexModuleAnalytification

/-! # Sections of the algebraization as sections of the analytic algebra -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Cohomology.ArtinComparison

variable {R : Over (Spec (.of ℂ))} {A : (complexPoints R).Sheaf CommRingCat}
variable {s : complexHolomorphicSheaf R ⟶ A}

/-- The direct image of the analytic algebra along the map to the scheme. -/
def analyticDirectImage (A : (complexPoints R).Sheaf CommRingCat) :
    TopCat.Sheaf CommRingCat (R.left : TopCat) :=
  (TopCat.Sheaf.pushforward CommRingCat (complexPointToScheme R)).obj A

theorem analyticDirectImage_obj (W : R.left.Opens) :
    (analyticDirectImage A).presheaf.obj (op W) = A.presheaf.obj (op (complexZariskiOpen R W)) :=
  rfl

/-! ### Open immersions in pullback squares -/

section Pullback

variable {Y X B S : Scheme} {q : Y ⟶ X} {i : Y ⟶ B} {j : X ⟶ S} {p : B ⟶ S}

theorem isOpenImmersion_of_isPullback [IsOpenImmersion j] (h : IsPullback q i j p) :
    IsOpenImmersion i := by
  rw [← h.isoPullback_hom_snd]
  infer_instance

theorem preimage_preimage_image_of_isPullback [IsOpenImmersion j] (h : IsPullback q i j p)
    (U : X.Opens) : i ⁻¹ᵁ p ⁻¹ᵁ (j ''ᵁ U) = q ⁻¹ᵁ U := by
  rw [← Scheme.Hom.comp_preimage, ← h.w, Scheme.Hom.comp_preimage, Scheme.Hom.preimage_image_eq]

theorem preimage_image_subset_range_of_isPullback [IsOpenImmersion j] (h : IsPullback q i j p)
    (U : X.Opens) : ((p ⁻¹ᵁ (j ''ᵁ U) : B.Opens) : Set B) ⊆ Set.range i := by
  intro x hx
  obtain ⟨y, rfl⟩ := (IsOpenImmersion.range_pullbackSnd j p).ge
    (Scheme.Hom.preimage_mono p (Scheme.Hom.image_le_opensRange j U) hx)
  refine ⟨h.isoPullback.inv y, ?_⟩
  rw [← h.isoPullback_inv_snd]
  rfl

theorem isIso_appLE_of_isPullback [IsOpenImmersion j] (h : IsPullback q i j p) (U : X.Opens) :
    IsIso (i.appLE (p ⁻¹ᵁ (j ''ᵁ U)) (q ⁻¹ᵁ U)
      (preimage_preimage_image_of_isPullback h U).ge) := by
  have := isOpenImmersion_of_isPullback h
  have := Scheme.Hom.isIso_app i _ (fun x hx => preimage_image_subset_range_of_isPullback h U hx)
  have : IsIso (homOfLE (preimage_preimage_image_of_isPullback h U).ge).op :=
    ⟨(homOfLE (preimage_preimage_image_of_isPullback h U).le).op, Subsingleton.elim _ _,
      Subsingleton.elim _ _⟩
  rw [Scheme.Hom.appLE]
  infer_instance

end Pullback

namespace AlgebraicAlgebraAtlas

variable (G : AlgebraicAlgebraAtlas s) [Smooth R.hom] [IsProper R.hom]

/-- The direct image of the structure sheaf of the algebraization. -/
def algebraizationDirectImage : R.left.Opensᵒᵖ ⥤ CommRingCat :=
  (Opens.map G.algebraizationHom.base).op ⋙ G.algebraization.presheaf

/-- On affine opens, sections of the algebraization are sections of the analytic algebra. -/
def affineSectionMap :
    (Scheme.AffineZariskiSite.toOpensFunctor R.left).op ⋙ G.algebraizationDirectImage ⟶
      (Scheme.AffineZariskiSite.toOpensFunctor R.left).op ⋙ (analyticDirectImage A).presheaf where
  app U := (G.sectionsIso U.unop).hom ≫
    CommRingCat.ofHom (G.algebraicSections U.unop.toOpens).subtype
  naturality U V i := by
    ext x
    exact congrArg Subtype.val (ConcreteCategory.congr_hom (G.sectionsIso_naturality i.unop) x)

/-- The sections of the algebraization over the preimage of an open map to sections of the
analytic algebra over its complex locus. -/
def sectionMap : G.algebraizationDirectImage ⟶ (analyticDirectImage A).presheaf :=
  Functor.IsCoverDense.sheafHom (G := Scheme.AffineZariskiSite.toOpensFunctor R.left)
    G.affineSectionMap

/-- The section map over an open of the scheme. -/
def sectionMapApp (W : R.left.Opens) :
    Γ(G.algebraization, G.algebraizationHom ⁻¹ᵁ W) ⟶ A.presheaf.obj (op (complexZariskiOpen R W)) :=
  G.sectionMap.app (op W)

theorem sectionMapApp_naturality {W W' : R.left.Opens} (h : W' ≤ W) :
    G.algebraization.presheaf.map (homOfLE (G.algebraizationHom.preimage_mono h)).op ≫
        G.sectionMapApp W' =
      G.sectionMapApp W ≫ A.presheaf.map (homOfLE (complexZariskiOpen_mono R h)).op :=
  G.sectionMap.naturality (homOfLE h).op

theorem sectionMapApp_affine (U : R.left.AffineZariskiSite) :
    G.sectionMapApp U.toOpens = (G.sectionsIso U).hom ≫
      CommRingCat.ofHom (G.algebraicSections U.toOpens).subtype :=
  congr_app (Functor.IsCoverDense.sheafHom_restrict_eq G.affineSectionMap) (op U)

/-! ### The comparison over an open subscheme -/

variable {X Y : Scheme} {j : X ⟶ R.left} [IsOpenImmersion j] {q : Y ⟶ X}
  {i : Y ⟶ G.algebraization}

/-- The section map over an open subscheme whose preimage is a given pullback. -/
def squareSectionMap (h : IsPullback q i j G.algebraizationHom) (U : X.Opens) :
    Γ(Y, q ⁻¹ᵁ U) ⟶ A.presheaf.obj (op (complexZariskiOpen R (j ''ᵁ U))) :=
  haveI := isIso_appLE_of_isPullback h U
  inv (i.appLE (G.algebraizationHom ⁻¹ᵁ (j ''ᵁ U)) (q ⁻¹ᵁ U)
    (preimage_preimage_image_of_isPullback h U).ge) ≫ G.sectionMapApp (j ''ᵁ U)

theorem squareSectionMap_restrict (h : IsPullback q i j G.algebraizationHom) {U V : X.Opens}
    (hVU : V ≤ U) :
    Y.presheaf.map (homOfLE (q.preimage_mono hVU)).op ≫ G.squareSectionMap h V =
      G.squareSectionMap h U ≫ A.presheaf.map
        (homOfLE (complexZariskiOpen_mono R (j.image_mono hVU))).op := by
  have := isIso_appLE_of_isPullback h U
  have := isIso_appLE_of_isPullback h V
  have key : Y.presheaf.map (homOfLE (q.preimage_mono hVU)).op ≫
      inv (i.appLE (G.algebraizationHom ⁻¹ᵁ (j ''ᵁ V)) (q ⁻¹ᵁ V)
        (preimage_preimage_image_of_isPullback h V).ge) =
      inv (i.appLE (G.algebraizationHom ⁻¹ᵁ (j ''ᵁ U)) (q ⁻¹ᵁ U)
        (preimage_preimage_image_of_isPullback h U).ge) ≫
        G.algebraization.presheaf.map
          (homOfLE (G.algebraizationHom.preimage_mono (j.image_mono hVU))).op := by
    rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq, Scheme.Hom.appLE_map,
      Scheme.Hom.map_appLE]
  simp only [squareSectionMap]
  rw [reassoc_of% key, Category.assoc, G.sectionMapApp_naturality (j.image_mono hVU)]

end AlgebraicAlgebraAtlas

end Langlands.Cohomology.ArtinComparison

import WeilConjectures.Mathlib.AlgebraicGeometry.Sites.SmallAffineZariski
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.Tactic.DepRewrite

/-! # Affine schemes over a scheme via the small affine Zariski site -/

noncomputable section
universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.AffineZariskiSite

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

namespace Langlands.AlgebraicGeometry.AffinePatching

variable {S : Scheme.{u}} {X Y Z T : Over S}

/-- Direct image of the structure sheaf, evaluated on the affine opens of the base. -/
def coord (X : Over S) : S.AffineZariskiSiteᵒᵖ ⥤ CommRingCat.{u} where
  obj U := Γ(X.left, X.hom ⁻¹ᵁ U.unop.1)
  map i := X.left.presheaf.map (homOfLE (X.hom.preimage_mono (toOpens_mono i.unop.le))).op
  map_id _ := X.left.presheaf.map_id _
  map_comp _ _ := X.left.presheaf.map_comp _ _

/-- The structural map on the affine site. -/
def scalar (X : Over S) : (toOpensFunctor S).op ⋙ S.presheaf ⟶ coord X where
  app U := X.hom.app U.unop.1
  naturality _ _ _ := X.hom.naturality _

lemma preimage (a : X ⟶ Y) (U : S.Opens) : a.left ⁻¹ᵁ Y.hom ⁻¹ᵁ U = X.hom ⁻¹ᵁ U := by
  rw [← Scheme.Hom.comp_preimage, Over.w]

/-- Pullback of functions along a morphism over the base. -/
def comap (a : X ⟶ Y) : coord Y ⟶ coord X where
  app U := a.left.appLE _ _ (preimage a U.unop.1).ge
  naturality _ _ _ := by simp only [coord, Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]

@[reassoc (attr := simp)]
lemma scalar_comap (a : X ⟶ Y) : scalar Y ≫ comap a = scalar X := by
  ext U : 2
  dsimp [scalar, comap]
  rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.app_eq_appLE]
  exact Scheme.Hom.appLE_congr_hom (Over.w a) _ _ _ _

@[simp] lemma comap_id (X : Over S) : comap (𝟙 X) = 𝟙 _ := by
  ext U : 2
  change Scheme.Hom.appLE (𝟙 X.left) (X.hom ⁻¹ᵁ U.unop.1) (X.hom ⁻¹ᵁ U.unop.1) le_rfl = 𝟙 _
  simp [Scheme.Hom.appLE]
  exact X.left.presheaf.map_id _

lemma comap_comp (a : X ⟶ Y) (b : Y ⟶ Z) : comap (a ≫ b) = comap b ≫ comap a := by
  ext U : 2
  simp only [comap, NatTrans.comp_app, Scheme.Hom.appLE_comp_appLE]
  rfl

lemma coequifibered_scalar (X : Over S) [IsAffineHom X.hom] : (scalar X).Coequifibered := by
  refine coequifibered_iff_forall_isLocalizationAway.mpr fun U r => ?_
  have h := U.2.preimage X.hom
  have e : X.hom ⁻¹ᵁ (U.basicOpen r).1 = X.left.basicOpen (X.hom.app U.1 r) :=
    Scheme.preimage_basicOpen _ _
  change @IsLocalization.Away Γ(X.left, X.hom ⁻¹ᵁ U.1) _ (X.hom.app U.1 r)
    Γ(X.left, X.hom ⁻¹ᵁ (U.basicOpen r).1) _
    (X.left.presheaf.map (homOfLE (X.hom.preimage_mono (toOpens_mono (U.basicOpen_le r)))).op).hom.toAlgebra
  rw! (castMode := .all) [e]
  exact h.isLocalization_basicOpen _

variable [IsAffineHom X.hom] [IsAffineHom Y.hom]

/-- The chart above a base affine open. -/
abbrev chart (X : Over S) [IsAffineHom X.hom] (U : S.AffineZariskiSite) :
    Spec ((coord X).obj (op U)) ⟶ X.left := (U.2.preimage X.hom).fromSpec

@[reassoc] lemma chart_scalar (X : Over S) [IsAffineHom X.hom] (U : S.AffineZariskiSite) :
    chart X U ≫ X.hom = Spec.map ((scalar X).app (op U)) ≫ U.2.fromSpec := by
  dsimp [scalar]
  rw [Scheme.Hom.app_eq_appLE, IsAffineOpen.SpecMap_appLE_fromSpec]

@[reassoc] lemma chart_comap (a : X ⟶ Y) (U : S.AffineZariskiSite) :
    chart X U ≫ a.left = Spec.map ((comap a).app (op U)) ≫ chart Y U :=
  (IsAffineOpen.SpecMap_appLE_fromSpec a.left _ _ _).symm

lemma chart_ext {W : Scheme.{u}} (X : Over S) [IsAffineHom X.hom]
    {a b : X.left ⟶ W} (h : ∀ U, chart X U ≫ a = chart X U ≫ b) : a = b := by
  refine Scheme.Cover.hom_ext (X.left.openCoverOfIsOpenCover _
    (.comap (iSup_affineOpens_eq_top S) X.hom.base.1)) _ _ fun U => ?_
  change (X.hom ⁻¹ᵁ U.1).ι ≫ a = (X.hom ⁻¹ᵁ U.1).ι ≫ b
  rw [← IsAffineOpen.isoSpec_hom_fromSpec (U.2.preimage X.hom), Category.assoc,
    Category.assoc]
  exact congrArg _ (h ⟨U.1, U.2⟩)

lemma comap_injective : Function.Injective (comap (X := X) (Y := Y)) := by
  intro a b h
  apply Over.OverMorphism.ext
  apply chart_ext X
  intro U
  rw [chart_comap, chart_comap, h]

private def piece (φ : coord Y ⟶ coord X) (U : ((directedCover S).pullback₁ X.hom).I₀) :
    ((directedCover S).pullback₁ X.hom).X U ⟶ Y.left :=
  (pullbackRestrictIsoRestrict X.hom U.1).hom ≫ (X.hom ⁻¹ᵁ U.1).toSpecΓ ≫
    Spec.map (φ.app (op U)) ≫ chart Y U

omit [IsAffineHom X.hom] in
private lemma compatible (φ : coord Y ⟶ coord X)
    {U V : ((directedCover S).pullback₁ X.hom).I₀} (i : U ⟶ V) :
    Scheme.Cover.trans ((directedCover S).pullback₁ X.hom) i ≫ piece φ V = piece φ U := by
  have w : (pullbackRestrictIsoRestrict X.hom U.1).inv ≫
      Scheme.Cover.trans ((directedCover S).pullback₁ X.hom) i ≫
      (pullbackRestrictIsoRestrict X.hom V.1).hom = X.left.homOfLE
        (X.hom.preimage_mono (toOpens_mono i.1.1)) := by
    rw [← cancel_mono (Scheme.Opens.ι _)]
    simp +instances [Scheme.Cover.trans, Scheme.Cover.locallyDirectedPullbackCover]
  have nat : (coord Y).map i.op ≫ φ.app (op U) = φ.app (op V) ≫
      X.left.presheaf.map (homOfLE (X.hom.preimage_mono (toOpens_mono i.1.1))).op := φ.naturality i.op
  unfold piece
  rw [← Iso.inv_comp_eq, reassoc_of% w, ← Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_assoc,
    ← Spec.map_comp_assoc, ← nat, Spec.map_comp_assoc]
  have eq : Spec.map ((coord Y).map i.op) ≫ chart Y V = chart Y U :=
    IsAffineOpen.map_fromSpec _ _ _
  rw [eq]

/-- Any morphism of relative coordinate algebras is induced by a scheme morphism. -/
lemma exists_comap (φ : coord Y ⟶ coord X) (hφ : scalar Y ≫ φ = scalar X) :
    ∃ a : X ⟶ Y, comap a = φ := by
  let a := Scheme.OpenCover.glueMorphismsOfLocallyDirected
    ((directedCover S).pullback₁ X.hom) (piece φ) (compatible φ)
  have ha (U : S.AffineZariskiSite) : chart X U ≫ a = Spec.map (φ.app (op U)) ≫ chart Y U := by
    have w : (X.hom ⁻¹ᵁ U.1).ι ≫ a = (X.hom ⁻¹ᵁ U.1).toSpecΓ ≫
        Spec.map (φ.app (op U)) ≫ chart Y U := by
      rw [← cancel_epi (pullbackRestrictIsoRestrict X.hom U.1).hom, ← Category.assoc]
      trans ((directedCover S).pullback₁ X.hom).f U ≫ a
      · congr 1; simp; rfl
      exact Scheme.OpenCover.map_glueMorphismsOfLocallyDirected _ _ (compatible φ) _
    unfold chart
    rw [← IsAffineOpen.isoSpec_inv_ι, Category.assoc, w, IsAffineOpen.isoSpec_inv_toSpecΓ_assoc]
  have hw : a ≫ Y.hom = X.hom := by
    apply chart_ext X
    intro U
    rw [← Category.assoc, ha, Category.assoc, chart_scalar, ← Spec.map_comp_assoc,
      ← NatTrans.comp_app, hφ, chart_scalar]
  let b : X ⟶ Y := Over.homMk a hw
  refine ⟨b, ?_⟩
  ext U : 2
  apply Spec.map_injective
  apply (cancel_mono (chart Y U.unop)).mp
  rw [← chart_comap]
  exact ha U.unop

/-- A presheaf of algebras with cartesian restriction to affine opens
is the direct image of the structure sheaf of an affine morphism. -/
lemma realize {F : S.AffineZariskiSiteᵒᵖ ⥤ CommRingCat.{u}}
    {α : (toOpensFunctor S).op ⋙ S.presheaf ⟶ F} (h : α.Coequifibered) :
    ∃ P : Over S, IsAffineHom P.hom ∧ ∃ e : coord P ≅ F, scalar P ≫ e.hom = α := by
  let P := Over.mk (relativeGluingData h).toBase
  refine ⟨P, inferInstanceAs (IsAffineHom (relativeGluingData h).toBase),
    NatIso.ofComponents (fun U => sectionsIso h U.unop) (fun i => sectionsIso_hom_naturality h i.unop), ?_⟩
  ext U : 2
  exact (congrArg (fun f => f ≫ (sectionsIso h U.unop).hom)
    (Scheme.Hom.app_eq_appLE (relativeGluingData h).toBase (U := U.unop.1))).trans
    (toBase_appLE_sectionsIso_hom h U.unop)

end Langlands.AlgebraicGeometry.AffinePatching

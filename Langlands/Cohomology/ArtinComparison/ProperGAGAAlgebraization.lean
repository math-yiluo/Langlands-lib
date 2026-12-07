import Langlands.Cohomology.ArtinComparison.ProperGAGAAlgebraicSections
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.RelativeGluing

/-! # The algebraization of an analytic algebra with an algebraic atlas -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Cohomology.ArtinComparison

variable {R : Over (Spec (.of ℂ))} {A : (complexPoints R).Sheaf CommRingCat}
variable {s : complexHolomorphicSheaf R ⟶ A}

theorem presheaf_map_map_self {U V : Opens (complexPoints R)} (f : op U ⟶ op V) (g : op V ⟶ op U)
    (x : A.presheaf.obj (op U)) : A.presheaf.map g (A.presheaf.map f x) = x := by
  rw [← ConcreteCategory.comp_apply, ← A.presheaf.map_comp, Subsingleton.elim (f ≫ g) (𝟙 _),
    A.presheaf.map_id]
  rfl

namespace AlgebraicAlgebraAtlas

variable (G : AlgebraicAlgebraAtlas s) [Smooth R.hom]

/-! ### Coordinates over an open of the atlas -/

/-- An open of the atlas as an object of the small affine Zariski site. -/
abbrev affineOpen (a : G.ι) : R.left.AffineZariskiSite := ⟨G.opens a, G.isAffineOpen a⟩

/-- Regular combinations of the frame over an open of the atlas, as algebraic sections. -/
def coordinateMap (a : G.ι) (w : Fin (G.rank a) → Γ(R.left, G.opens a)) :
    G.affineSections.obj (op (G.affineOpen a)) :=
  ⟨analyticSectionLinearCombination s (homOfLE (complexZariskiOpen_mono R le_rfl)) (G.frame a)
      (fun k => complexAnalytification R _ (w k)), G.isAlgebraicSection_combination a le_rfl w⟩

omit [Smooth R.hom] in
theorem coordinateMap_val (a : G.ι) (w : Fin (G.rank a) → Γ(R.left, G.opens a)) :
    (G.coordinateMap a w).1 = analyticSectionLinearCombination s
      (homOfLE (complexZariskiOpen_mono R le_rfl)) (G.frame a)
        (fun k => complexAnalytification R _ (w k)) :=
  rfl

omit [Smooth R.hom] in
theorem coordinateMap_add (a : G.ι) (w w' : Fin (G.rank a) → Γ(R.left, G.opens a)) :
    G.coordinateMap a (w + w') = G.coordinateMap a w + G.coordinateMap a w' := by
  apply Subtype.ext
  change _ = (G.coordinateMap a w).1 + (G.coordinateMap a w').1
  simp only [coordinateMap_val, Pi.add_apply, map_add]
  exact analyticSectionLinearCombination_add _ _ _ _ _

omit [Smooth R.hom] in
theorem coordinateMap_smul (a : G.ι) (c : Γ(R.left, G.opens a))
    (w : Fin (G.rank a) → Γ(R.left, G.opens a)) :
    G.coordinateMap a (c • w) =
      G.affineScalar.app (op (G.affineOpen a)) c * G.coordinateMap a w := by
  apply Subtype.ext
  change _ = (G.affineScalar.app (op (G.affineOpen a)) c).1 * (G.coordinateMap a w).1
  rw [coordinateMap_val, coordinateMap_val]
  exact G.combination_regular_mul a le_rfl c w

theorem coordinateMap_bijective (a : G.ι) : Function.Bijective (G.coordinateMap a) := by
  refine ⟨fun w w' h => G.combination_injective a le_rfl (congrArg Subtype.val h), ?_⟩
  rintro ⟨σ, hσ⟩
  obtain ⟨w, hw⟩ := hσ a
  change A.presheaf.map _ σ = analyticSectionLinearCombination s
    (homOfLE (complexZariskiOpen_mono R (inf_le_right : G.opens a ⊓ G.opens a ≤ G.opens a)))
    (G.frame a) (fun k => complexAnalytification R (G.opens a ⊓ G.opens a) (w k)) at hw
  have hle : G.opens a ≤ G.opens a ⊓ G.opens a := le_inf le_rfl le_rfl
  refine ⟨fun k => R.left.presheaf.map (homOfLE hle).op (w k), Subtype.ext ?_⟩
  rw [coordinateMap_val]
  have h := congrArg (A.presheaf.map (homOfLE (complexZariskiOpen_mono R hle)).op) hw
  have h2 := G.combination_restrict a (inf_le_right : G.opens a ⊓ G.opens a ≤ G.opens a) hle w
  exact (h2.symm.trans h.symm).trans (presheaf_map_map_self _ _ σ)

/-- Over an open of the atlas, the algebraic sections are a finite free module over the regular
functions, with basis the frame. -/
theorem finite_flat_affineScalar (a : G.ι) :
    (G.affineScalar.app (op (G.affineOpen a))).hom.Finite ∧
      (G.affineScalar.app (op (G.affineOpen a))).hom.Flat := by
  let φ : Γ(R.left, G.opens a) →+* G.affineSections.obj (op (G.affineOpen a)) :=
    (G.affineScalar.app (op (G.affineOpen a))).hom
  show φ.Finite ∧ φ.Flat
  let := φ.toAlgebra
  let e : (Fin (G.rank a) → Γ(R.left, G.opens a)) ≃ₗ[Γ(R.left, G.opens a)]
      G.affineSections.obj (op (G.affineOpen a)) :=
    LinearEquiv.ofBijective
      { toFun := G.coordinateMap a
        map_add' := G.coordinateMap_add a
        map_smul' := fun c w => by rw [Algebra.smul_def]; exact G.coordinateMap_smul a c w }
      (G.coordinateMap_bijective a)
  let b := Module.Basis.ofEquivFun e.symm
  have : Module.Free Γ(R.left, G.opens a) (G.affineSections.obj (op (G.affineOpen a))) :=
    Module.Free.of_basis b
  have : Module.Finite Γ(R.left, G.opens a) (G.affineSections.obj (op (G.affineOpen a))) :=
    Module.Finite.of_basis b
  exact ⟨(inferInstance : Module.Finite _ _), (inferInstance : Module.Flat _ _)⟩

/-! ### Gluing the algebraic sections -/

variable [IsProper R.hom]

/-- The relative gluing data of the algebraic sections over the affine opens. -/
def glueData := Scheme.AffineZariskiSite.relativeGluingData G.coequifibered_affineScalar

instance : (G.glueData.functor ⋙ Scheme.forget).IsLocallyDirected :=
  Scheme.Cover.RelativeGluingData.instIsLocallyDirectedI₀CompFunctorForgetOfIsThin ..

/-- The scheme glued from the spectra of the algebraic sections over affine opens. -/
def algebraization : Scheme := G.glueData.glued

/-- The open cover of the algebraization by the spectra of the algebraic sections over the affine
opens. -/
def algebraizationCover : G.algebraization.OpenCover := G.glueData.cover

/-- The open immersion of the spectrum of the algebraic sections over an affine open into the
algebraization. -/
def coverMap (U : R.left.AffineZariskiSite) :
    Spec (G.affineSections.obj (op U)) ⟶ G.algebraization :=
  G.algebraizationCover.f U

instance (U : R.left.AffineZariskiSite) : IsOpenImmersion (G.coverMap U) :=
  G.algebraizationCover.map_prop U

/-- The structure morphism of the algebraization. -/
def algebraizationHom : G.algebraization ⟶ R.left := G.glueData.toBase

@[reassoc]
theorem ι_algebraizationHom (U : R.left.AffineZariskiSite) :
    G.coverMap U ≫ G.algebraizationHom =
      Spec.map (G.affineScalar.app (op U)) ≫ U.2.fromSpec :=
  colimit.ι_desc _ _


theorem algebraizationHom_preimage (U : R.left.AffineZariskiSite) :
    G.algebraizationHom ⁻¹ᵁ U.toOpens = (G.coverMap U).opensRange := by
  simpa using! G.glueData.toBase_preimage_eq_opensRange_ι U

theorem algebraizationCover_f_eq {U V : R.left.AffineZariskiSite} (i : U ⟶ V) :
    G.coverMap U =
      Spec.map (G.affineSections.map i.op) ≫ G.coverMap V :=
  (colimit.w G.glueData.functor i).symm

set_option backward.isDefEq.respectTransparency false in
/-- The restriction of the structure morphism over an affine open is the spectrum of the
structure map of the algebraic sections, up to isomorphisms. -/
theorem of_restrict_affineOpen (P : MorphismProperty Scheme) [P.RespectsIso]
    (U : R.left.AffineZariskiSite) (h : P (Spec.map (G.affineScalar.app (op U)))) :
    P (G.algebraizationHom ∣_ U.toOpens) := by
  let e := IsOpenImmersion.isoOfRangeEq (G.algebraizationHom ⁻¹ᵁ U.toOpens).ι
    (G.coverMap U) (by simpa using congr($(G.algebraizationHom_preimage U).1))
  rw [← MorphismProperty.cancel_left_of_respectsIso P e.inv,
    ← MorphismProperty.cancel_right_of_respectsIso P _ U.2.isoSpec.hom]
  convert! h
  refine (cancel_mono U.2.fromSpec).mp ?_
  simp [IsAffineOpen.isoSpec_hom, e, ι_algebraizationHom]

set_option backward.isDefEq.respectTransparency false in
instance : IsFinite G.algebraizationHom := by
  rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsFinite) _ G.iSup_opens]
  exact fun a => G.of_restrict_affineOpen @IsFinite (G.affineOpen a)
    ((IsFinite.SpecMap_iff _).mpr (G.finite_flat_affineScalar a).1)

set_option backward.isDefEq.respectTransparency false in
instance : Flat G.algebraizationHom := by
  rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @Flat) _ G.iSup_opens]
  exact fun a => G.of_restrict_affineOpen @Flat (G.affineOpen a)
    (Flat.SpecMap_iff.mpr (G.finite_flat_affineScalar a).2)

/-! ### Sections of the algebraization over affine opens -/

theorem top_le_preimage_preimage (U : R.left.AffineZariskiSite) :
    ⊤ ≤ G.coverMap U ⁻¹ᵁ G.algebraizationHom ⁻¹ᵁ U.toOpens := by
  intro x _
  rw [Scheme.Hom.mem_preimage, G.algebraizationHom_preimage]
  exact ⟨x, rfl⟩

/-- The sections of the algebraization over the preimage of an affine open are the algebraic
sections over the affine open. -/
def sectionsIso (U : R.left.AffineZariskiSite) :
    Γ(G.algebraization, G.algebraizationHom ⁻¹ᵁ U.toOpens) ≅ G.affineSections.obj (op U) :=
  G.algebraization.presheaf.mapIso
    (eqToIso (by simpa using! (G.algebraizationHom_preimage U).symm)).op ≪≫
  (G.coverMap U).appIso ⊤ ≪≫ Scheme.ΓSpecIso _

set_option backward.isDefEq.respectTransparency false in
theorem sectionsIso_hom (U : R.left.AffineZariskiSite) :
    (G.sectionsIso U).hom = (G.coverMap U).appLE (G.algebraizationHom ⁻¹ᵁ U.toOpens) ⊤
      (G.top_le_preimage_preimage U) ≫ (Scheme.ΓSpecIso _).hom := by
  simp only [sectionsIso, Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom, eqToIso.hom,
    Scheme.Hom.appIso_hom']
  rw [Scheme.Hom.map_appLE_assoc]

theorem appLE_congr_hom {X Y : Scheme} {f g : X ⟶ Y} (h : f = g) (U : Y.Opens) (V : X.Opens)
    (e : V ≤ f ⁻¹ᵁ U) : f.appLE U V e = g.appLE U V (h ▸ e) := by
  subst h
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem sectionsIso_naturality {U V : R.left.AffineZariskiSite} (i : U ⟶ V) :
    G.algebraization.presheaf.map (homOfLE (G.algebraizationHom.preimage_mono
        (Scheme.AffineZariskiSite.toOpens_mono (leOfHom i)))).op ≫
      (G.sectionsIso U).hom = (G.sectionsIso V).hom ≫ G.affineSections.map i.op := by
  rw [sectionsIso_hom, sectionsIso_hom, Scheme.Hom.map_appLE_assoc,
    appLE_congr_hom (G.algebraizationCover_f_eq i), ← Scheme.Hom.appLE_comp_appLE _ _ _ ⊤,
    Category.assoc, Category.assoc, ← Scheme.ΓSpecIso_naturality]
  · rfl
  · exact fun _ _ => trivial

end AlgebraicAlgebraAtlas

end Langlands.Cohomology.ArtinComparison

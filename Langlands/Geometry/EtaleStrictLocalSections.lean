import Langlands.Cohomology.EtaleFiniteness.LocallyConstantInverseImage
import Langlands.Geometry.EtaleCoefficientDiagramPullback
import Langlands.Geometry.EtaleInverseImageConstant
import WeilConjectures.AlgebraicGeometry.Sites.StrictlyHenselian

/-! # Sections of locally constant systems over strictly henselian spectra -/

noncomputable section

namespace Langlands.Geometry.EtaleDerivedGlobalPullback

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite
open EtaleDerivedSections EtaleGeometricDiagram EtaleInverseImage
open Langlands.Cohomology

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {R : Type u} [CommRing R]

local notation "I[" f "]" => inverseImage f R
local notation "C[" X "]" => constantSheaf (Scheme.smallEtaleTopology X) (ModuleCat R)

/-- The unit identifies a coefficient module with the global sections of its
constant sheaf on the spectrum of a strictly henselian local ring. -/
theorem isIso_constantSectionsUnit (A : Type u) [CommRing A] [IsStrictlyHenselianLocalRing A]
    (M : ModuleCat.{u} R) :
    IsIso ((constantSheafΓAdj (Spec (CommRingCat.of A)).smallEtaleTopology
      (ModuleCat.{u} R)).unit.app M) := by
  let Z := Spec (CommRingCat.of A)
  let e := (sectionsIso Z R).app (C[Z].obj M)
  have he := constantSheafΓAdj_unit_sectionsIso (R := R) Z M
  let P := (Functor.const Z.Etaleᵒᵖ).obj M
  let φ := toSheafify Z.smallEtaleTopology P
  have : IsIso (φ.app (op (Scheme.etaleTerminal A))) := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    refine ⟨fun a b hab => ?_, fun s => ?_⟩
    · have hS := Presheaf.equalizerSieve_mem Z.smallEtaleTopology φ a b hab
      simpa using Scheme.id_mem_of_mem_smallEtaleTopology_of_isStrictlyHenselianLocalRing A _ hS
    · obtain ⟨t, ht⟩ := Scheme.id_mem_of_mem_smallEtaleTopology_of_isStrictlyHenselianLocalRing A _
        (Presheaf.imageSieve_mem Z.smallEtaleTopology φ s)
      exact ⟨t, ht.trans (by simp)⟩
  have hTop : IsIso (φ.app (op (⊤_ Z.Etale))) := by
    let d := (Scheme.isTerminalEtaleTerminal A).uniqueUpToIso
      (Limits.terminalIsTerminal (C := Z.Etale))
    have hd := NatTrans.naturality φ d.inv.op
    have : IsIso (φ.app (op (Scheme.etaleTerminal A)) ≫
        (sheafify Z.smallEtaleTopology P).map d.inv.op) := inferInstance
    have : IsIso (P.map d.inv.op ≫ φ.app (op (⊤_ Z.Etale))) := hd.symm ▸ inferInstance
    exact IsIso.of_isIso_comp_left (P.map d.inv.op) _
  have : IsIso ((constantSheafΓAdj Z.smallEtaleTopology (ModuleCat.{u} R)).unit.app M ≫ e.hom) :=
    he.symm ▸ hTop
  exact IsIso.of_isIso_comp_right _ e.hom

private theorem exists_constant_inverseImage_strictLocal {A : Type u} [CommRing A]
    [IsStrictlyHenselianLocalRing A] {X : Scheme.{u}} (p : Spec (.of A) ⟶ X)
    (G : ModuleSheaf X R) (hG : IsFiniteLocallyConstantEtaleSheaf G) :
    ∃ M : ModuleCat.{u} R, Nonempty ((I[p]).obj G ≅ C[Spec (CommRingCat.of A)].obj M) := by
  obtain ⟨U, M, ⟨y, hy⟩, _, ⟨e⟩⟩ := hG.inverseImage p (IsLocalRing.closedPoint A)
  have : Etale U.hom := U.prop
  obtain ⟨s, hs⟩ := Scheme.exists_section_of_etale_of_isStrictlyHenselianLocalRing U.hom y hy
  let H := (I[p]).obj G
  exact ⟨M, ⟨((inverseImageId R (Spec (CommRingCat.of A))).app H).symm ≪≫
    (inverseImageCongr R hs.symm).app H ≪≫ ((inverseImageComp R U.hom s).app H).symm ≪≫
    (I[s]).mapIso ((inverseImageIsoRestriction U.hom R).app H ≪≫ e) ≪≫
    (inverseImageConstantIso s R).app M⟩⟩

private theorem isIso_sectionsPullback_strictLocal_constant
    {A B : Type u} [CommRing A] [CommRing B]
    [IsStrictlyHenselianLocalRing A] [IsStrictlyHenselianLocalRing B]
    (f : Spec (.of B) ⟶ Spec (.of A)) (M : ModuleCat.{u} R) :
    IsIso ((sectionsPullback f R).app (C[Spec (CommRingCat.of A)].obj M)) := by
  let X := Spec (CommRingCat.of A)
  let Z := Spec (CommRingCat.of B)
  let e := (sections Z R).mapIso ((inverseImageConstantIso f R).app M)
  let uA := (constantSheafΓAdj X.smallEtaleTopology (ModuleCat.{u} R)).unit.app M
  let uB := (constantSheafΓAdj Z.smallEtaleTopology (ModuleCat.{u} R)).unit.app M
  have : IsIso uA := isIso_constantSectionsUnit A M
  have : IsIso uB := isIso_constantSectionsUnit B M
  have h : uA ≫ (sectionsPullback f R).app (C[X].obj M) ≫ e.hom = uB :=
    unit_sectionsPullback_inverseImageConstantIso f R M
  have : IsIso (uA ≫ (sectionsPullback f R).app (C[X].obj M) ≫ e.hom) := h.symm ▸ inferInstance
  have := IsIso.of_isIso_comp_left uA ((sectionsPullback f R).app (C[X].obj M) ≫ e.hom)
  exact IsIso.of_isIso_comp_right _ e.hom

/-- Every map between strictly henselian spectra induces an isomorphism on
sections of the pullback of a finite locally constant coefficient sheaf. -/
theorem isIso_sectionsPullback_strictLocal {A B : Type u} [CommRing A] [CommRing B]
    [IsStrictlyHenselianLocalRing A] [IsStrictlyHenselianLocalRing B]
    {X : Scheme.{u}} (p : Spec (.of A) ⟶ X) (f : Spec (.of B) ⟶ Spec (.of A))
    (G : ModuleSheaf X R) (hG : IsFiniteLocallyConstantEtaleSheaf G) :
    IsIso ((sectionsPullback f R).app ((I[p]).obj G)) := by
  obtain ⟨M, ⟨e⟩⟩ := exists_constant_inverseImage_strictLocal p G hG
  have := isIso_sectionsPullback_strictLocal_constant f M
  have hn := (sectionsPullback f R).naturality e.hom
  let Z := Spec (CommRingCat.of B)
  have : IsIso ((sectionsPullback f R).app ((I[p]).obj G) ≫
      ((I[f]) ⋙ sections Z R).map e.hom) := by
    rw [← hn]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (((I[f]) ⋙ sections Z R).map e.hom)

variable {X Y Z : Scheme.{u}}

/-- For a map over the coefficient model, pull back sections and identify the
coefficients along the commuting triangle. -/
def modelSectionsPullback (S : ℕᵒᵖ ⥤ ModuleSheaf X R)
    {p : Y ⟶ X} {q : Z ⟶ X} (f : Z ⟶ Y) (hf : f ≫ p = q) :
    (S ⋙ I[p]) ⋙ sections Y R ⟶ (S ⋙ I[q]) ⋙ sections Z R :=
  whiskerLeft (S ⋙ I[p]) (sectionsPullback f R) ≫
    (Functor.associator _ _ _).inv ≫
    whiskerRight (whiskerLeft S (projectionInverseImageIso R p q f hf).hom) (sections Z R)

theorem modelSectionsPullback_app (S : ℕᵒᵖ ⥤ ModuleSheaf X R)
    {p : Y ⟶ X} {q : Z ⟶ X} (f : Z ⟶ Y) (hf : f ≫ p = q) (m : ℕᵒᵖ) :
    (modelSectionsPullback S f hf).app m =
      sectionsPullbackWithCoefficients f R
        ((projectionInverseImageIso R p q f hf).hom.app (S.obj m)) := by
  simp only [modelSectionsPullback, sectionsPullbackWithCoefficients, NatTrans.comp_app,
    whiskerLeft_app, whiskerRight_app, associator_inv_app, Category.id_comp, Functor.comp_obj]

theorem modelSectionsPullback_comp (S : ℕᵒᵖ ⥤ ModuleSheaf X R)
    {W : Scheme.{u}} {p : Y ⟶ X} {q : Z ⟶ X} {r : W ⟶ X}
    {f : Z ⟶ Y} {g : W ⟶ Z} {k : W ⟶ Y}
    (hf : f ≫ p = q) (hg : g ≫ q = r) (hk : k ≫ p = r) (e : g ≫ f = k) :
    modelSectionsPullback S f hf ≫ modelSectionsPullback S g hg = modelSectionsPullback S k hk := by
  subst k
  refine NatTrans.ext (funext fun m => ?_)
  simp only [NatTrans.comp_app, modelSectionsPullback_app, sectionsPullbackWithCoefficients]
  let G := S.obj m
  let α := (projectionInverseImageIso R p q f hf).hom.app G
  let secZ := sections Z R
  let secW := sections W R
  have h := (sectionsPullback g R).naturality α
  change secZ.map α ≫ (sectionsPullback g R).app ((I[q]).obj G) =
    (sectionsPullback g R).app ((I[f]).obj ((I[p]).obj G)) ≫ secW.map ((I[g]).map α) at h
  rw [Category.assoc, reassoc_of% h, ← secW.map_comp,
    projectionInverseImageIso_paste R p q r f g (g ≫ f) hf hg hk rfl G]
  simp only [projectionInverseImageIso, inverseImageCongr_refl, Iso.trans_refl]
  rw [secW.map_comp, sectionsPullback_comp_assoc]

/-- The canonical pullback of the whole diagram along a map between strictly
henselian spectra is an isomorphism. -/
def modelSectionsStrictLocalIso {A B : Type u} [CommRing A] [CommRing B]
    [IsStrictlyHenselianLocalRing A] [IsStrictlyHenselianLocalRing B]
    (S : ℕᵒᵖ ⥤ ModuleSheaf X R) (hS : ∀ m, IsFiniteLocallyConstantEtaleSheaf (S.obj m))
    {p : Spec (.of A) ⟶ X} {q : Spec (.of B) ⟶ X} (f : Spec (.of B) ⟶ Spec (.of A))
    (hf : f ≫ p = q) :
    (S ⋙ I[p]) ⋙ sections (Spec (.of A)) R ≅ (S ⋙ I[q]) ⋙ sections (Spec (.of B)) R := by
  letI (m : ℕᵒᵖ) : IsIso ((modelSectionsPullback S f hf).app m) := by
    rw [modelSectionsPullback_app]
    have := isIso_sectionsPullback_strictLocal p f (S.obj m) (hS m)
    unfold sectionsPullbackWithCoefficients
    infer_instance
  exact NatIso.ofComponents (fun m => asIso ((modelSectionsPullback S f hf).app m))
    (fun k => (modelSectionsPullback S f hf).naturality k)

end Langlands.Geometry.EtaleDerivedGlobalPullback

import Langlands.Cohomology.ContractibleAcyclicity
import Langlands.Cohomology.TopologicalCohomologyPullbackResolution

/-! # Homotopy invariance of cohomology with locally constant coefficients -/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Topology

set_option autoImplicit false

universe u

namespace Langlands.Cohomology.LocallyConstantCohomology

open Langlands.Sheaf Langlands.Cohomology.TopologicalDerivedSections
  Langlands.Cohomology.IntervalProjection Langlands.Cohomology.AcyclicResolution

variable (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M] [Module R M]

/-- Ordinary cohomology with coefficients in the sheaf of locally constant `M`-valued
functions. -/
abbrev lcCohomology (X : TopCat.{u}) (q : ℕ) : ModuleCat.{u} R :=
  (ordinaryCohomology X R q).obj (LocallyConstantFunctions.sheaf X R M)

/-- Pullback along a continuous map on cohomology with locally constant coefficients, with
the coefficient map given by composition of locally constant functions with the map. -/
def lcPullback {X Y : TopCat.{u}} (f : X ⟶ Y) (q : ℕ) :
    lcCohomology R M Y q ⟶ lcCohomology R M X q :=
  cohomologyPushforwardMap R f q (LocallyConstantFunctions.comapHom R M f)

@[simp]
theorem lcPullback_id (X : TopCat.{u}) (q : ℕ) : lcPullback R M (𝟙 X) q = 𝟙 _ :=
  cohomologyPushforwardMap_id R X q _

@[reassoc]
theorem lcPullback_comp {X Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Z ⟶ X) (q : ℕ) :
    lcPullback R M f q ≫ lcPullback R M g q = lcPullback R M (g ≫ f) q :=
  cohomologyPushforwardMap_comp R f g q _ _

/-- For an injective resolution, the comparison map of its augmentation is invertible. -/
theorem isIso_resolutionComparison_injective {C : Type*} [Category C] [Abelian C]
    [HasInjectiveResolutions C] {D : Type*} [Category D] [Abelian D] (F : C ⥤ D) [F.Additive]
    {A : C} (I : InjectiveResolution A) (n : ℕ) : IsIso (resolutionComparison F I.ι n) := by
  rw [resolutionComparison_eq F I.ι I (𝟙 _) (Category.comp_id _) n, comparison,
    CategoryTheory.Functor.map_id, Category.id_comp]
  infer_instance

/-- Pullback along the projection `X × [0,1] → X` is an isomorphism. The direct image of an
injective resolution on the cylinder is an injective resolution on the base
(`IntervalProjection.pushforwardResolution`), and global sections of a direct image are global
sections upstairs. -/
theorem isIso_lcPullback_proj (X : TopCat.{u}) (q : ℕ) :
    IsIso (lcPullback R M (proj X) q) := by
  let J := injectiveResolution (LocallyConstantFunctions.sheaf (cyl X) R M)
  let K := pushforwardResolution J
  let k : K.cocomplex ⟶
      ((TopCat.Sheaf.pushforward (ModuleCat.{u} R) (proj X)).mapHomologicalComplex _).obj
        J.cocomplex := 𝟙 _
  have hk_iso : IsIso k := inferInstanceAs (IsIso (𝟙 K.cocomplex))
  have hk : K.ι.f 0 ≫ k.f 0 =
      LocallyConstantFunctions.comapHom R M (proj X) ≫
        (TopCat.Sheaf.pushforward (ModuleCat.{u} R) (proj X)).map (J.ι.f 0) :=
    (Category.comp_id (K.ι.f 0)).trans rfl
  have h := resolutionComparison_cohomologyPushforwardMap R (proj X) K.ι J.ι
    (LocallyConstantFunctions.comapHom R M (proj X)) k hk q
  have h1 := isIso_resolutionComparison_injective
    (Langlands.Sheaf.CompactSupport.globalSections (X := X) (R := R)) K q
  have h2 := isIso_resolutionComparison_injective
    (Langlands.Sheaf.CompactSupport.globalSections (X := cyl X) (R := R)) J q
  have h3 : IsIso (sectionsPushforwardMap R (proj X) k) := by
    have hc (n : ℕ) : IsIso ((sectionsPushforwardMap R (proj X) k).f n) := by
      rw [sectionsPushforwardMap_f]
      have : IsIso (k.f n) := inferInstanceAs (IsIso (𝟙 (K.cocomplex.X n)))
      exact Functor.map_isIso _ _
    exact HomologicalComplex.Hom.isIso_of_components _
  have h5 : IsIso (resolutionComparison
      (Langlands.Sheaf.CompactSupport.globalSections (X := X) (R := R)) K.ι q ≫
        cohomologyPushforwardMap R (proj X) q (LocallyConstantFunctions.comapHom R M (proj X))) := by
    rw [h]
    have : IsIso (HomologicalComplex.homologyMap (sectionsPushforwardMap R (proj X) k) q) :=
      inferInstance
    exact IsIso.comp_isIso' this h2
  exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ h1 h5

/-- Pullback along a level `x ↦ (x, t)` of the cylinder is the inverse of pullback along the
projection, so it does not depend on `t`. -/
theorem lcPullback_level (X : TopCat.{u}) (t : unitInterval) (q : ℕ) :
    haveI := isIso_lcPullback_proj R M X q
    lcPullback R M (level X t) q = inv (lcPullback R M (proj X) q) := by
  have := isIso_lcPullback_proj R M X q
  apply IsIso.eq_inv_of_hom_inv_id
  rw [lcPullback_comp, level_comp_proj, lcPullback_id]

/-- Homotopic maps induce the same pullback on cohomology with locally constant
coefficients. -/
theorem lcPullback_eq_of_homotopic {X Y : TopCat.{u}} {f g : X ⟶ Y}
    (h : ContinuousMap.Homotopic f.hom g.hom) (q : ℕ) :
    lcPullback R M f q = lcPullback R M g q := by
  obtain ⟨F⟩ := h
  let H : cyl X ⟶ Y := TopCat.ofHom ⟨fun p => F (p.2, p.1), by fun_prop⟩
  have h0 : level X 0 ≫ H = f := by
    ext x
    exact F.apply_zero x
  have h1 : level X 1 ≫ H = g := by
    ext x
    exact F.apply_one x
  rw [← h0, ← h1, ← lcPullback_comp, ← lcPullback_comp, lcPullback_level, lcPullback_level]

/-- A map with a homotopy inverse induces an isomorphism on cohomology with locally constant
coefficients. -/
theorem isIso_lcPullback_of_homotopic {X Y : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ X)
    (hgf : ContinuousMap.Homotopic (g ≫ f).hom (𝟙 Y : Y ⟶ Y).hom)
    (hfg : ContinuousMap.Homotopic (f ≫ g).hom (𝟙 X : X ⟶ X).hom) (q : ℕ) :
    IsIso (lcPullback R M f q) :=
  ⟨⟨lcPullback R M g q, by
    rw [lcPullback_comp, lcPullback_eq_of_homotopic R M hgf, lcPullback_id], by
    rw [lcPullback_comp, lcPullback_eq_of_homotopic R M hfg, lcPullback_id]⟩⟩

/-- Pullback along a homeomorphism is an isomorphism. -/
theorem isIso_lcPullback_of_isIso {X Y : TopCat.{u}} (f : X ⟶ Y) [IsIso f] (q : ℕ) :
    IsIso (lcPullback R M f q) :=
  isIso_lcPullback_of_homotopic R M f (inv f) (by rw [IsIso.inv_hom_id])
    (by rw [IsIso.hom_inv_id]) q

/-- The projection `W × F → F` with contractible `W`, as a map of topological spaces. -/
def prodSnd (W F : Type u) [TopologicalSpace W] [TopologicalSpace F] :
    TopCat.of (W × F) ⟶ TopCat.of F :=
  TopCat.ofHom ContinuousMap.snd

/-- For contractible `W`, pullback along the projection `W × F → F` is an isomorphism. -/
theorem isIso_lcPullback_prodSnd (W F : Type u) [TopologicalSpace W] [TopologicalSpace F]
    [ContractibleSpace W] (q : ℕ) : IsIso (lcPullback R M (prodSnd W F) q) := by
  obtain ⟨w, ⟨H⟩⟩ := id_nullhomotopic W
  let i : TopCat.of F ⟶ TopCat.of (W × F) :=
    TopCat.ofHom ⟨fun x => (w, x), by fun_prop⟩
  refine isIso_lcPullback_of_homotopic R M (prodSnd W F) i ?_ ?_ q
  · have : i ≫ prodSnd W F = 𝟙 _ := rfl
    rw [this]
  · have e : (prodSnd W F ≫ i).hom = (ContinuousMap.const W w).prodMap (ContinuousMap.id F) := by
      ext p <;> rfl
    have e' : (𝟙 (TopCat.of (W × F)) : TopCat.of (W × F) ⟶ TopCat.of (W × F)).hom =
        (ContinuousMap.id W).prodMap (ContinuousMap.id F) := by
      ext p <;> rfl
    rw [e, e']
    exact ⟨(H.symm).prodMap (ContinuousMap.Homotopy.refl _)⟩

end Langlands.Cohomology.LocallyConstantCohomology

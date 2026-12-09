import Langlands.Cohomology.ArtinComparison.ProjectiveHyperplaneCohomologyStabilization
import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceAnalyticCohomologyFiniteness
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.CategoryTheory.Sites.Adjunction
import WeilConjectures.Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import WeilConjectures.CategoryTheory.Sites.SheafComposeMonoidal

/-! # Exactness of the complex-vector-space sheaf of a holomorphic module -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Opposite TopologicalSpace
open Langlands.Cohomology.TopologicalDerivedSections

namespace Langlands.Cohomology.ArtinComparison

private abbrev forgetComplexScalars (X : TopCat.{0}) :
    Sheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℂ) ⥤
      Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} :=
  sheafCompose (Opens.grothendieckTopology X) (forget₂ (ModuleCat ℂ) AddCommGrpCat)

local instance (X : TopCat) : (forgetComplexScalars X).Additive where
  map_add := by
    intros
    apply Sheaf.hom_ext
    ext U s
    rfl

local instance (X : TopCat) : PreservesFiniteLimits (forgetComplexScalars X) := by
  have : PreservesFiniteLimits (forgetComplexScalars X ⋙ sheafToPresheaf _ AddCommGrpCat) :=
    inferInstanceAs (PreservesFiniteLimits (sheafToPresheaf _ _ ⋙
      (Functor.whiskeringRight (Opens X)ᵒᵖ _ _).obj (forget₂ (ModuleCat ℂ) AddCommGrpCat)))
  exact preservesFiniteLimits_of_reflects_of_preserves _ (sheafToPresheaf _ _)

local instance (X : TopCat) : PreservesFiniteColimits (forgetComplexScalars X) := by
  let adj := ModuleCat.forget₂CoinduceAdj ℂ
  have := (Sheaf.adjunction (Opens.grothendieckTopology X) adj).isLeftAdjoint
  exact preservesFiniteColimits_of_natIso
    (sheafToPresheafCompWhiskeringRightCompPresheafToSheafIso _ _)

variable (Y : Over (Spec (.of ℂ)))

instance complexAnalyticModuleToComplexSheaf_additive :
    (complexAnalyticModuleToComplexSheaf Y).Additive where
  map_add := by
    intros
    apply Sheaf.hom_ext
    ext U s
    rfl

/-- Exactness of a short complex of holomorphic modules is detected on the associated complex
vector-space sheaves. -/
theorem complexAnalyticModuleToComplexSheaf_exact_iff
    (S : ShortComplex (SheafOfModules.{0} (complexHolomorphicRings Y))) :
    (S.map (complexAnalyticModuleToComplexSheaf Y)).Exact ↔ S.Exact := by
  let E : SheafOfModules.{0} (complexHolomorphicRings Y) ⥤
      Sheaf (Opens.grothendieckTopology (complexPoints Y)) (ModuleCat ℂ) :=
    complexAnalyticModuleToComplexSheaf Y
  have : E.PreservesZeroMorphisms :=
    inferInstanceAs (complexAnalyticModuleToComplexSheaf Y).PreservesZeroMorphisms
  let T := S.map E
  change T.Exact ↔ S.Exact
  exact (T.exact_map_iff_of_faithful (forgetComplexScalars (complexPoints Y))).symm.trans
    (Stacks.SheafOfModules.exact_iff_toSheaf_exact (complexHolomorphicRings Y) S)

instance complexAnalyticModuleToComplexSheaf_preservesHomology :
    (complexAnalyticModuleToComplexSheaf Y).PreservesHomology :=
  ((Functor.exact_tfae (complexAnalyticModuleToComplexSheaf Y)).out 2 3).mp fun S hS =>
    (complexAnalyticModuleToComplexSheaf_exact_iff Y S).mpr hS

/-- The map on global sections of the associated complex vector-space sheaves is the
holomorphic module morphism evaluated on the whole space. -/
theorem complexAnalyticModuleToComplexSheaf_globalSections_surjective_iff
    {F G : SheafOfModules.{0} (complexHolomorphicRings Y)} (f : F ⟶ G) :
    Function.Surjective ((Langlands.Sheaf.CompactSupport.globalSections
      (X := complexPoints Y) (R := ℂ)).map ((complexAnalyticModuleToComplexSheaf Y).map f)) ↔
      Function.Surjective (f.val.app (op ⊤)) :=
  Iff.rfl

/-- The hyperplane stabilization of global sections expressed for holomorphic modules. -/
def ComplexAnalyticModuleCohomologyStabilizationStatement : Prop :=
  ∀ (Y : Over (Spec (.of ℂ)))
    (F : ℕ → SheafOfModules.{0} (complexHolomorphicRings Y))
    (f : ∀ m : ℕ, F m ⟶ F (m + 1)),
    (∀ m, Module.Finite ℂ ((complexAnalyticModuleCohomology Y 1).obj (F m) : Type)) →
    (∀ᶠ m in atTop, IsZero ((complexAnalyticModuleCohomology Y 2).obj (kernel (f m)))) →
    (∀ᶠ m in atTop, IsZero ((complexAnalyticModuleCohomology Y 1).obj (cokernel (f m)))) →
    ∀ᶠ m in atTop, Function.Surjective ((cokernel.π (f m)).val.app (op ⊤))

theorem complexAnalyticModuleCohomologyStabilization :
    ComplexAnalyticModuleCohomologyStabilizationStatement := by
  intro Y F f hFinite hKernel hCokernel
  let G := complexAnalyticModuleToComplexSheaf Y
  have hK : PreservesFiniteLimits G := Functor.preservesFiniteLimits_of_preservesHomology G
  have hQ : PreservesFiniteColimits G := Functor.preservesFiniteColimits_of_preservesHomology G
  have h := projectiveHyperplaneCohomologyStabilization (complexPoints Y) ℂ
    (fun m => G.obj (F m)) (fun m => G.map (f m)) hFinite
    (hKernel.mono fun m hm => hm.of_iso
      ((ordinaryCohomology (complexPoints Y) ℂ 2).mapIso (PreservesKernel.iso G (f m)).symm))
    (hCokernel.mono fun m hm => hm.of_iso
      ((ordinaryCohomology (complexPoints Y) ℂ 1).mapIso (PreservesCokernel.iso G (f m)).symm))
  filter_upwards [h] with m hm
  let Γ := Langlands.Sheaf.CompactSupport.globalSections (X := complexPoints Y) (R := ℂ)
  have hcomp : Epi (Γ.map (G.map (cokernel.π (f m))) ≫
      Γ.map (PreservesCokernel.iso G (f m)).hom) := by
    rw [← Γ.map_comp, PreservesCokernel.π_iso_hom]
    exact hm
  have hep : Epi (Γ.map (G.map (cokernel.π (f m)))) := by
    have := epi_comp (Γ.map (G.map (cokernel.π (f m))) ≫
      Γ.map (PreservesCokernel.iso G (f m)).hom) (Γ.map (PreservesCokernel.iso G (f m)).inv)
    rw [Category.assoc, ← Γ.map_comp, Iso.hom_inv_id, Γ.map_id, Category.comp_id] at this
    exact this
  exact (complexAnalyticModuleToComplexSheaf_globalSections_surjective_iff Y _).mp
    ((ModuleCat.epi_iff_surjective _).mp hep)

end Langlands.Cohomology.ArtinComparison

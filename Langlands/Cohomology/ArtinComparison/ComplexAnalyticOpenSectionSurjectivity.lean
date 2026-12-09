import Langlands.Cohomology.ArtinComparison.ComplexAnalyticOpenCoherence
import Langlands.Cohomology.RightDerivedSequence
import Mathlib.CategoryTheory.Sites.Adjunction
import Mathlib.Topology.Sheaves.Over
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.Abelian
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.CoherenceClosure
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FreeSheafSections
import WeilConjectures.Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import WeilConjectures.CategoryTheory.Sites.SheafComposeMonoidal

/-! # Global combinations of generators on an acyclic analytic open -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Langlands.Cohomology.TopologicalDerivedSections
open Stacks.SheafOfModules

namespace Langlands.Cohomology.ArtinComparison

private abbrev forgetComplexScalars (X : TopCat.{0}) :
    Sheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℂ) ⥤
      Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} :=
  sheafCompose (Opens.grothendieckTopology X) (forget₂ (ModuleCat ℂ) AddCommGrpCat)

private local instance (X : TopCat) : (forgetComplexScalars X).Additive where
  map_add := by
    intros
    apply Sheaf.hom_ext
    ext V s
    rfl

private local instance (X : TopCat) : PreservesFiniteLimits (forgetComplexScalars X) := by
  have : PreservesFiniteLimits (forgetComplexScalars X ⋙ sheafToPresheaf _ AddCommGrpCat) :=
    inferInstanceAs (PreservesFiniteLimits (sheafToPresheaf _ _ ⋙
      (Functor.whiskeringRight (Opens X)ᵒᵖ _ _).obj (forget₂ (ModuleCat ℂ) AddCommGrpCat)))
  exact preservesFiniteLimits_of_reflects_of_preserves _ (sheafToPresheaf _ _)

private local instance (X : TopCat) : PreservesFiniteColimits (forgetComplexScalars X) := by
  let adj := ModuleCat.forget₂CoinduceAdj ℂ
  have := (Sheaf.adjunction (Opens.grothendieckTopology X) adj).isLeftAdjoint
  exact preservesFiniteColimits_of_natIso
    (sheafToPresheafCompWhiskeringRightCompPresheafToSheafIso _ _)

private theorem exact_iff_forgetComplexScalars (X : TopCat)
    (S : ShortComplex (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℂ))) :
    (S.map (forgetComplexScalars X)).Exact ↔ S.Exact :=
  S.exact_map_iff_of_faithful (forgetComplexScalars X)

variable (Y : Over (Spec (.of ℂ))) (U : Opens (complexPoints Y))

private local instance : (complexAnalyticModuleOnToComplexSheaf Y U).Additive where
  map_add := by
    intros
    apply Sheaf.hom_ext
    ext V s
    rfl

private local instance : (complexAnalyticModuleOnToComplexSheaf Y U).PreservesHomology := by
  let E := complexAnalyticModuleOnToComplexSheaf Y U
  have : E.PreservesZeroMorphisms :=
    inferInstanceAs (complexAnalyticModuleOnToComplexSheaf Y U).PreservesZeroMorphisms
  refine ((Functor.exact_tfae E).out 2 3).mp fun S hS => ?_
  let T := S.map E
  change T.Exact
  exact (exact_iff_forgetComplexScalars (TopCat.of U) T).1
    ((exact_iff_toSheaf_exact (complexHolomorphicRingsOn Y U) S).2 hS)

private theorem surjective_app_top_of_epi
    {F G : SheafOfModules.{0} (complexHolomorphicRingsOn Y U)} (p : F ⟶ G) [Epi p]
    (hK : IsZero ((complexAnalyticModuleOnToComplexSheaf Y U ⋙
      ordinaryCohomology (TopCat.of U) ℂ 1).obj (kernel p))) :
    Function.Surjective (p.val.app (op ⊤)) := by
  let := HasDerivedCategory.standard (ModuleSheaf (TopCat.of U) ℂ)
  let := HasDerivedCategory.standard (ModuleCat.{0} ℂ)
  let E := complexAnalyticModuleOnToComplexSheaf Y U
  let Γ := Langlands.Sheaf.CompactSupport.globalSections (X := TopCat.of U) (R := ℂ)
  let S := ShortComplex.mk (kernel.ι p) p (kernel.condition p)
  have hS : S.ShortExact := .mk' (ShortComplex.exact_kernel p) inferInstance inferInstance
  have : PreservesFiniteLimits E := Functor.preservesFiniteLimits_of_preservesHomology E
  have : PreservesFiniteColimits E := Functor.preservesFiniteColimits_of_preservesHomology E
  have : Epi ((Γ.rightDerived 0).map (E.map p)) :=
    (DerivedPlus.rightDerived_exact₃ Γ (hS.map_of_exact E) 0 1 rfl).epi_f
      (hK.eq_of_tgt _ _)
  have eq : Γ.map (E.map p) = (Γ.rightDerivedZeroIsoSelf.inv.app (E.obj F)) ≫
      (Γ.rightDerived 0).map (E.map p) ≫ (Γ.rightDerivedZeroIsoSelf.hom.app (E.obj G)) := by
    simp
  have hp : Epi (Γ.map (E.map p)) := by rw [eq]; infer_instance
  exact (ModuleCat.epi_iff_surjective (Γ.map (E.map p))).1 hp

private def openSliceToModules :
    SheafOfModules.{0} ((complexHolomorphicRings Y).over U) ⥤
      SheafOfModules.{0} (complexHolomorphicRingsOn Y U) :=
  SheafOfModules.pushforward (F := U.overEquivalence.inverse)
    (R := (complexHolomorphicRings Y).over U) (S := complexHolomorphicRingsOn Y U) (𝟙 _)

/-- A finite family generating a coherent module on an analytic open also generates its
sections there if coherent modules on the open have vanishing first cohomology. -/
def ComplexAnalyticOpenSectionSurjectivityStatement : Prop :=
  ∀ (Y : Over (Spec (.of ℂ))) (U : Opens (complexPoints Y))
    (F : SheafOfModules.{0} (complexHolomorphicRings Y)) (I : Type) [Fintype I]
    (s : I → F.val.obj (op U)),
    IsCoherent (.unit (complexHolomorphicRings Y)) → IsCoherent F →
    Epi (freeToOver F s) →
    (∀ G : SheafOfModules.{0} (complexHolomorphicRingsOn Y U), IsCoherent G →
      IsZero ((complexAnalyticModuleOnToComplexSheaf Y U ⋙
        ordinaryCohomology (TopCat.of U) ℂ 1).obj G)) →
    Function.Surjective (fun a : I → (complexHolomorphicRings Y).obj.obj (op U) =>
      ∑ i, a i • s i)

set_option backward.isDefEq.respectTransparency false in
theorem complexAnalyticOpenSectionSurjectivity : ComplexAnalyticOpenSectionSurjectivityStatement := by
  intro Y U F I _ s hO hF hp hVanishing
  let p := freeToOver F s
  have : Epi p := hp
  let A := openSliceToModules Y U
  have : A.IsEquivalence := SheafOfModules.isEquivalence_pushforward_of_isIso
    U.overEquivalence.symm (𝟙 _)
  let p' := A.map p
  have : Epi p' := inferInstanceAs (Epi (A.map p))
  let R := complexHolomorphicRingsOn Y U
  have hF' : IsCoherent (A.obj (F.over U)) := complexAnalyticModuleRestrict_isCoherent Y U F hF
  have hO' : IsCoherent (.unit R) := complexAnalyticModuleRestrict_isCoherent Y U _ hO
  have hFree : IsCoherent (SheafOfModules.free (R := R) I) :=
    isCoherent_sigma (fun _ : I => .unit R) (fun _ => hO')
  have hSource : IsCoherent (A.obj (SheafOfModules.free (R := (complexHolomorphicRings Y).over U) I)) :=
    (coherentModules R).prop_of_iso (SheafOfModules.mapFreeIso A I (Iso.refl _)) hFree
  have hK : IsCoherent (kernel p') := isCoherent_kernel p'
  have hSurj := surjective_app_top_of_epi Y U p' (hVanishing _ hK)
  let V := U.overEquivalence.inverse.obj ⊤
  change Function.Surjective (p.val.app (op V)) at hSurj
  let e : V ≅ Over.mk (𝟙 U) := Over.isoMk (eqToIso (Opens.isOpenEmbedding_obj_top U))
  intro t
  obtain ⟨b, hb⟩ := hSurj ((F.over U).val.map e.hom.op t)
  have ht : p.val.app (op (Over.mk (𝟙 U))) ((SheafOfModules.free I).val.map e.inv.op b) = t := by
    rw [PresheafOfModules.naturality_apply, hb, ← PresheafOfModules.map_comp_apply, ← op_comp,
      Iso.inv_hom_id]
    exact (F.over U).val.map_id_apply (op (Over.mk (𝟙 U))) t
  obtain ⟨a, ha⟩ := exists_eq_sum_smul_freeHomEquiv p (op (Over.mk (𝟙 U)))
    ((SheafOfModules.free I).val.map e.inv.op b)
  simp only [p, freeToOver, Equiv.apply_symm_apply] at ha
  refine ⟨a, (Finset.sum_congr rfl fun i _ => ?_).trans (ha.trans ht)⟩
  congr 1
  exact (res_id F (s i)).symm

end Langlands.Cohomology.ArtinComparison

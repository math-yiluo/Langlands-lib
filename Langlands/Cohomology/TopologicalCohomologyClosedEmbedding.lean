import Langlands.Cohomology.TopologicalCohomologyPullbackResolution
import Langlands.Cohomology.ExactBaseChange.ResolutionMap
import Langlands.Cohomology.ExactBaseChange.PullbackFunctoriality
import Langlands.Cohomology.SingularCochainSheaf.FlasqueModule
import Langlands.Cohomology.DisjointOpenSections

/-! # Ordinary cohomology and direct image along a closed embedding -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 650000

namespace Langlands.Cohomology.TopologicalDerivedSections

open Langlands.Sheaf AcyclicResolution ExactBaseChange

variable {X Y : TopCat.{u}} (R : Type u) [CommRing R] (f : X ⟶ Y)

set_option hygiene false in
local notation "Mod" => ModuleCat.{u} R
set_option hygiene false in
local notation "dir" => TopCat.Sheaf.pushforward Mod f
set_option hygiene false in
local notation "stalk(" T "," x ")" => TopCat.Sheaf.forget Mod T ⋙ TopCat.Presheaf.stalkFunctor Mod x
local notation "Γ₀" T:max => Langlands.Sheaf.CompactSupport.globalSections (X := T) (R := R)

private instance directImageAdditive : (dir).Additive where
  map_add {_ _ _ _} := rfl

private def pushforwardStalkIso (hf : IsInducing f) (x : X) :
    dir ⋙ stalk(Y,f x) ≅ stalk(X,x) :=
  NatIso.ofComponents (fun A => by
    have := TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing Mod hf A.presheaf x
    exact asIso (A.presheaf.stalkPushforward Mod f x)) (by
    intro A B r
    apply TopCat.Presheaf.stalk_hom_ext
    intro O hx
    change ((dir).obj A).presheaf.germ O (f x) hx ≫
        (TopCat.Presheaf.stalkFunctor Mod (f x)).map ((dir).map r).hom ≫
          B.presheaf.stalkPushforward Mod f x =
      ((dir).obj A).presheaf.germ O (f x) hx ≫
        A.presheaf.stalkPushforward Mod f x ≫ (TopCat.Presheaf.stalkFunctor Mod x).map r.hom
    erw [TopCat.Presheaf.stalkFunctor_map_germ_assoc,
      TopCat.Presheaf.stalkPushforward_germ Mod f B.presheaf O x hx,
      TopCat.Presheaf.stalkPushforward_germ_assoc Mod f A.presheaf O x hx,
      TopCat.Presheaf.stalkFunctor_map_germ]
    rfl)

private theorem isZero_pushforwardStalk_of_not_mem (hc : IsClosed (Set.range f))
    (A : ModuleSheaf X R) (y : Y) (hy : y ∉ Set.range f) :
    IsZero ((stalk(Y,y)).obj ((dir).obj A)) := by
  let F : Y.Presheaf Mod := ((dir).obj A).presheaf
  change IsZero (F.stalk y)
  rw [ModuleCat.isZero_iff_subsingleton]
  suffices hh : ∀ t : F.stalk y, t = 0 from ⟨fun s t => (hh s).trans (hh t).symm⟩
  intro t
  obtain ⟨U, hU, s, rfl⟩ := F.exists_germ_eq t
  let V : Opens Y := ⟨(Set.range f)ᶜ, hc.isOpen_compl⟩
  let W := U ⊓ V
  let b : W ⟶ U := homOfLE inf_le_left
  have hW : y ∈ W := ⟨hU, hy⟩
  have hpre : (Opens.map f).obj W = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    exact False.elim (hx.2 ⟨x, rfl⟩)
  have : Subsingleton (F.obj (op W)) := by
    change Subsingleton (A.obj.obj (op ((Opens.map f).obj W)))
    rw [hpre]
    exact DisjointOpenSections.subsingleton_bot A
  rw [← F.germ_res_apply b y hW s, Subsingleton.elim (F.map b.op s) 0, map_zero]

/-- Direct image along an inducing map with closed image is exact on module sheaves. -/
theorem pushforward_preservesHomology_of_closedImage (hf : IsInducing f)
    (hc : IsClosed (Set.range f)) : (dir).PreservesHomology := by
  apply Functor.preservesHomology_of_map_exact
  intro D hD
  rw [TopCat.Sheaf.exact_iff_stalkFunctor_map_exact] at hD ⊢
  intro y
  by_cases hy : y ∈ Set.range f
  · obtain ⟨x, rfl⟩ := hy
    let e := pushforwardStalkIso R f hf x
    let E : ((D.map dir).map (stalk(Y,f x))) ≅ D.map (stalk(X,x)) :=
      ShortComplex.isoMk (e.app D.X₁) (e.app D.X₂) (e.app D.X₃)
        (e.hom.naturality D.f).symm (e.hom.naturality D.g).symm
    exact ShortComplex.exact_of_iso E.symm (hD x)
  · exact ShortComplex.exact_of_isZero_X₂ _ (isZero_pushforwardStalk_of_not_mem R f hc D.X₂ y hy)

/-- If direct image is exact, the canonical cohomology map with the identity
direct-image coefficient morphism is invertible. -/
theorem isIso_cohomologyPushforwardMap_id_of_exact [(dir).PreservesHomology]
    (B : ModuleSheaf X R) (n : ℕ) :
    IsIso (cohomologyPushforwardMap R f n (𝟙 ((dir).obj B))) := by
  let J := injectiveResolution B
  let ε := mapResolutionAugmentation dir J.ι
  have : QuasiIso ε := ExactBaseChange.quasiIso_mapResolutionAugmentation dir J.ι
  have hAcyclic (i k : ℕ) :
      IsZero (((Γ₀ Y).rightDerived (k + 1)).obj ((((dir).mapHomologicalComplex _).obj J.cocomplex).X i)) := by
    have : (J.cocomplex.X i).IsFlasque := CompactSoft.isFlasque_of_injective (J.cocomplex.X i)
    have : ((dir).obj (J.cocomplex.X i)).IsFlasque := inferInstance
    change IsZero (((Γ₀ Y).rightDerived (k + 1)).obj ((dir).obj (J.cocomplex.X i)))
    exact ModuleFlasque.isZero_ordinaryCohomology_succ_of_isFlasque k _
  have : IsIso (resolutionComparison (Γ₀ Y) ε n) :=
    isIso_resolutionComparison_of_acyclic (Γ₀ Y) ε hAcyclic n
  have : IsIso (resolutionComparison (Γ₀ X) J.ι n) := by
    change IsIso (resolutionComparison (Γ₀ X) (injectiveResolution B).ι n)
    rw [resolutionComparison_injectiveResolution]
    infer_instance
  have hs : sectionsPushforwardMap R f (𝟙 (((dir).mapHomologicalComplex _).obj J.cocomplex)) =
      𝟙 (((Γ₀ X).mapHomologicalComplex _).obj J.cocomplex) := by
    apply HomologicalComplex.hom_ext
    intro i
    rw [sectionsPushforwardMap_f]
    exact (Γ₀ Y).map_id _
  have he := resolutionComparison_cohomologyPushforwardMap R f ε J.ι
    (𝟙 ((dir).obj B)) (𝟙 _) (by simp [ε]) n
  erw [hs, HomologicalComplex.homologyMap_id, Category.id_comp] at he
  have : IsIso (resolutionComparison (Γ₀ Y) ε n ≫ cohomologyPushforwardMap R f n (𝟙 ((dir).obj B))) := by
    erw [he]
    infer_instance
  exact IsIso.of_isIso_comp_left (resolutionComparison (Γ₀ Y) ε n) _

/-- The canonical cohomology map from a closed direct image to the original
cohomology is invertible. -/
theorem isIso_cohomologyPushforwardMap_closedImage (hf : IsInducing f)
    (hc : IsClosed (Set.range f)) (B : ModuleSheaf X R) (n : ℕ) :
    IsIso (cohomologyPushforwardMap R f n (𝟙 ((dir).obj B))) := by
  have := pushforward_preservesHomology_of_closedImage R f hf hc
  exact isIso_cohomologyPushforwardMap_id_of_exact R f B n

end Langlands.Cohomology.TopologicalDerivedSections

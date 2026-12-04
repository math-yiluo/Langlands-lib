import Langlands.Cohomology.DisjointOpenSections
import Langlands.Cohomology.OpenDerivedEvaluation
import Mathlib.Algebra.Category.ModuleCat.AB

/-! # Ordinary cohomology on a finite disjoint open cover -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Cohomology.DisjointOpenSections

variable {X : TopCat.{u}} (R : Type u) [CommRing R] {I : Type u} [Finite I]
  (U : I → Opens X) (hU : Pairwise fun i j => U i ⊓ U j = ⊥) (h : iSup U = ⊤)

set_option hygiene false in
local notation "Mod" => ModuleCat.{u} R
set_option hygiene false in
local notation "A" => X.Sheaf Mod
set_option hygiene false in
local notation "Γ" => Langlands.Sheaf.CompactSupport.globalSections (X := X) (R := R)

private def sectionFamily : A ⥤ Discrete I ⥤ Mod where
  obj F := Discrete.functor fun j => F.obj.obj (op (U j))
  map f := Discrete.natTrans fun j => f.hom.app (op (U j.as))
  map_id _ := by ext j; rfl
  map_comp _ _ := by ext j; rfl

private instance : (sectionFamily R U).Additive where
  map_add {_ _ f g} := by ext j; rfl

private instance : (lim : (Discrete I ⥤ Mod) ⥤ Mod).Additive where
  map_add {F G f g} := by
    apply limit.hom_ext
    intro j
    simp only [lim_map, limMap_π, Preadditive.add_comp, NatTrans.app_add, Preadditive.comp_add]

omit [Finite I] in
/-- The categorical product of a discrete diagram of modules is their product module. -/
def discreteModuleLimitIso (T : Discrete I ⥤ Mod) :
    limit T ≅ ModuleCat.of R (∀ j : I, T.obj ⟨j⟩) := by
  let c : Cone T := ⟨ModuleCat.of R (∀ j : I, T.obj ⟨j⟩), Discrete.natTrans fun j =>
    ModuleCat.ofHom (LinearMap.proj (R := R) (φ := fun j : I => T.obj ⟨j⟩) j.as)⟩
  let hc : IsLimit c :=
    { lift := fun s => ModuleCat.ofHom (LinearMap.pi fun j => (s.π.app ⟨j⟩).hom)
      fac := fun _ j => by cases j; rfl
      uniq := fun s m hm => by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        funext j
        exact ConcreteCategory.congr_hom (hm ⟨j⟩) x }
  exact (limit.isLimit T).conePointUniqueUpToIso hc

omit [Finite I] in
@[simp] theorem discreteModuleLimitIso_hom_apply (T : Discrete I ⥤ Mod) (s : ↑(limit T)) (j : I) :
    (discreteModuleLimitIso R T).hom s j = limit.π T ⟨j⟩ s := by
  have h : (discreteModuleLimitIso R T).hom ≫ ModuleCat.ofHom (LinearMap.proj j) =
      limit.π T ⟨j⟩ := by
    unfold discreteModuleLimitIso
    exact IsLimit.conePointUniqueUpToIso_hom_comp _ _ _
  exact ConcreteCategory.congr_hom h s

include hU h in
private def sectionFamilyLimitIsoApp (F : A) : (Γ).obj F ≅ limit ((sectionFamily R U).obj F) :=
  F.obj.mapIso (eqToIso (congrArg op h.symm)) ≪≫ disjointCoverSectionsIso U hU F ≪≫
    (discreteModuleLimitIso R ((sectionFamily R U).obj F)).symm

omit [Finite I] in
private theorem sectionFamilyLimitIsoApp_proj (F : A) (j : I) (s : ↑((Γ).obj F)) :
    limit.π ((sectionFamily R U).obj F) ⟨j⟩ ((sectionFamilyLimitIsoApp R U hU h F).hom s) =
      F.obj.map (homOfLE (le_top : U j ≤ ⊤)).op s := by
  have hw : (discreteModuleLimitIso R ((sectionFamily R U).obj F)).inv ≫
      limit.π ((sectionFamily R U).obj F) ⟨j⟩ = ModuleCat.ofHom (LinearMap.proj j) := by
    unfold discreteModuleLimitIso
    exact IsLimit.conePointUniqueUpToIso_inv_comp _ _ _
  simp only [sectionFamilyLimitIsoApp, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    ConcreteCategory.comp_apply]
  rw [← ConcreteCategory.comp_apply, hw]
  change F.obj.map (Opens.leSupr U j).op (F.obj.map (eqToHom (congrArg op h.symm)) s) = _
  rw [← ConcreteCategory.comp_apply, ← F.obj.map_comp]
  congr 1

include hU h in
private def sectionFamilyLimitIso : Γ ≅ sectionFamily R U ⋙ lim :=
  NatIso.ofComponents (sectionFamilyLimitIsoApp R U hU h) (by
    intro F G f
    apply limit.hom_ext
    intro j
    cases j with
    | mk j =>
      rw [Category.assoc, Category.assoc, Functor.comp_map, lim_map, limMap_π]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro s
      simp only [ConcreteCategory.comp_apply]
      refine (sectionFamilyLimitIsoApp_proj R U hU h G j _).trans ?_
      refine Eq.trans ?_ (congrArg (fun y => ((sectionFamily R U).map f).app ⟨j⟩ y)
        (sectionFamilyLimitIsoApp_proj R U hU h F j s).symm)
      exact (NatTrans.naturality_apply f.hom (homOfLE (le_top : U j ≤ ⊤)).op s).symm)

/-- Ordinary cohomology on a finite disjoint open cover is the product of the
cohomology modules of the restrictions. The comparison uses the exact product
functor and the actual right derived evaluation on each member. -/
def disjointOpenCohomologyIso (F : A) (n : ℕ) :
    (TopologicalDerivedSections.ordinaryCohomology X R n).obj F ≅
      ModuleCat.of R (∀ j : I,
        (TopologicalDerivedSections.ordinaryCohomology (TopCat.of (U j)) R n).obj
          ((OpenDerivedEvaluation.restrict (U j) R).obj F)) := by
  let Φ := sectionFamily R U
  let D := (Φ.rightDerived n).obj F
  let H := Discrete.functor fun j : I =>
    (TopologicalDerivedSections.ordinaryCohomology (TopCat.of (U j)) R n).obj
      ((OpenDerivedEvaluation.restrict (U j) R).obj F)
  let e1 := DerivedComparison.rightDerivedCompIso Φ lim (𝟭 A) Γ
    ((sectionFamilyLimitIso R U hU h).symm ≪≫ (Functor.leftUnitor Γ).symm) n
  let e2 : D ≅ H := Discrete.natIso fun j => by
    let ev := (CategoryTheory.evaluation (Discrete I) Mod).obj j
    let E := OpenDerivedEvaluation.evaluation (U j.as) R
    let e : Φ ⋙ ev ≅ (𝟭 A) ⋙ E := Iso.refl _
    exact (DerivedComparison.rightDerivedCompIso Φ ev (𝟭 A) E e n).app F ≪≫
      (OpenDerivedEvaluation.rightDerivedEvaluationIso (U j.as) R n).app F
  exact (e1.app F).symm ≪≫ lim.mapIso e2 ≪≫ discreteModuleLimitIso R H

end Langlands.Cohomology.DisjointOpenSections

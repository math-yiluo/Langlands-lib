import Langlands.AlgebraicGeometry.Modules.CechResolution.AllSeqCohomology

/-! # Restriction from all Čech tuples to increasing tuples -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

set_option backward.isDefEq.respectTransparency false

namespace Langlands.AlgebraicGeometry.Modules.CechResolution.AllSeq

open Langlands.AlgebraicGeometry.Modules.DerivedSections

section Sheaves

variable {X : Scheme.{u}} (𝒰 : X.OrderedAffineCover) (M : X.Modules)

/-- The projection to the strictly increasing tuples in sheafified Čech degree `p`. -/
def restrictIncreasingTerm (p : ℕ) : term 𝒰.U M p ⟶ cechTerm 𝒰 M p :=
  biproduct.lift fun s : 𝒰.Idx p =>
    biproduct.π (fun t : Fin (p + 1) → 𝒰.ι => sheafOn M (inter 𝒰.U t)) s.1

@[reassoc]
lemma restrictIncreasingTerm_π (p : ℕ) (s : 𝒰.Idx p) :
    restrictIncreasingTerm 𝒰 M p ≫
      biproduct.π (fun t : 𝒰.Idx p => sheafOn M (𝒰.inter t)) s =
    biproduct.π (fun t : Fin (p + 1) → 𝒰.ι => sheafOn M (inter 𝒰.U t)) s.1 :=
  biproduct.lift_π _ _

lemma restrictIncreasingTerm_d (p : ℕ) :
    restrictIncreasingTerm 𝒰 M p ≫ cechD 𝒰 M p =
      d 𝒰.U M p ≫ restrictIncreasingTerm 𝒰 M (p + 1) := by
  refine biproduct.hom_ext _ _ fun s => ?_
  rw [Category.assoc, cechD_π, Category.assoc, restrictIncreasingTerm_π, d_π]
  simp only [Preadditive.comp_sum, Preadditive.comp_zsmul, restrictIncreasingTerm_π_assoc]
  rfl

/-- The map of sheafified resolutions given by restriction to increasing tuples. -/
def restrictIncreasingComplex : complex 𝒰.U M ⟶ cechComplex 𝒰 M :=
  CochainComplex.ofHom (restrictIncreasingTerm 𝒰 M) (fun p => by
    simpa only [complex, cechComplex, CochainComplex.of_d] using restrictIncreasingTerm_d 𝒰 M p)

@[simp]
lemma restrictIncreasingComplex_f (p : ℕ) :
    (restrictIncreasingComplex 𝒰 M).f p = restrictIncreasingTerm 𝒰 M p :=
  rfl

lemma augmentation_restrictIncreasingTerm :
    augmentation 𝒰.U M ≫ restrictIncreasingTerm 𝒰 M 0 = CechResolution.augmentation 𝒰 M := by
  refine biproduct.hom_ext _ _ fun s => ?_
  rw [Category.assoc, restrictIncreasingTerm_π, augmentation_π, CechResolution.augmentation_π]
  rfl

lemma aug_restrictIncreasingComplex :
    aug 𝒰.U M ≫ restrictIncreasingComplex 𝒰 M = cechAug 𝒰 M := by
  ext : 1
  simpa only [HomologicalComplex.comp_f, aug, cechAug,
    CochainComplex.fromSingle₀Equiv_symm_apply_f_zero, restrictIncreasingComplex_f] using
    augmentation_restrictIncreasingTerm 𝒰 M

end Sheaves

section Cochains

variable {R : CommRingCat.{u}} {X : Scheme.{u}} (π : X ⟶ Spec R)
  (𝒰 : X.OrderedAffineCover) (M : X.Modules)

/-- The induced map on global sections, in the two cochain coordinate systems. -/
def restrictIncreasingCochain :
    cochainComplex π 𝒰.U M ⟶ cechCochainComplex π 𝒰 M :=
  (sectionsComplexIso π 𝒰.U M).inv ≫
    ((relativeGlobalSections π).mapHomologicalComplex _).map (restrictIncreasingComplex 𝒰 M) ≫
      (CechResolution.sectionsComplexIso π 𝒰 M).hom

lemma restrictIncreasingCochain_f_apply (p : ℕ) (c : cochain π 𝒰.U M p) (s : 𝒰.Idx p) :
    (restrictIncreasingCochain π 𝒰 M).f p c s = c s.1 := by
  let x := (sectionsComplexIso π 𝒰.U M).inv.f p c
  have hx : toCochainFun 𝒰.U M x = c := by
    change (sectionsComplexIso π 𝒰.U M).hom.f p ((sectionsComplexIso π 𝒰.U M).inv.f p c) = c
    rw [← ConcreteCategory.comp_apply, ← HomologicalComplex.comp_f, Iso.inv_hom_id,
      HomologicalComplex.id_f, ConcreteCategory.id_apply]
  have h : (restrictIncreasingCochain π 𝒰 M).f p c =
      CechResolution.toCochainFun 𝒰 M ((restrictIncreasingTerm 𝒰 M p).app ⊤ x) := by
    simp only [restrictIncreasingCochain, HomologicalComplex.comp_f, ConcreteCategory.comp_apply]
    rfl
  rw [h, ← hx]
  simp only [CechResolution.toCochainFun, toCochainFun, CechResolution.cr, cr,
    CechResolution.toSec, toSec]
  rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, restrictIncreasingTerm_π]
  rfl

variable [IsSeparated π] [M.IsQuasicoherent]

/-- Restriction to increasing tuples commutes with the comparison to actual cohomology. -/
theorem cohomologyIso_restrictIncreasing (n : ℕ) :
    HomologicalComplex.homologyMap (restrictIncreasingCochain π 𝒰 M) n ≫
        (cechCohomologyIso π 𝒰 M n).hom =
      (cohomologyIso π 𝒰.U M 𝒰.iSup_eq_top 𝒰.isAffineOpen n).hom := by
  have := quasiIso_aug 𝒰.U M 𝒰.iSup_eq_top
  have := quasiIso_cechAug 𝒰 M
  have haug : aug 𝒰.U M ≫ restrictIncreasingComplex 𝒰 M =
      (CochainComplex.single₀ X.Modules).map (𝟙 M) ≫ cechAug 𝒰 M := by
    rw [CategoryTheory.Functor.map_id, Category.id_comp, aug_restrictIncreasingComplex]
  have key := Langlands.Cohomology.AcyclicResolution.resolutionComparison_naturality
    (relativeGlobalSections π) (aug 𝒰.U M) (cechAug 𝒰 M) (𝟙 M)
    (restrictIncreasingComplex 𝒰 M) haug n
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at key
  have e : HomologicalComplex.homologyMap (restrictIncreasingCochain π 𝒰 M) n ≫
      HomologicalComplex.homologyMap (CechResolution.sectionsComplexIso π 𝒰 M).inv n =
      HomologicalComplex.homologyMap (sectionsComplexIso π 𝒰.U M).inv n ≫
        HomologicalComplex.homologyMap
          (((relativeGlobalSections π).mapHomologicalComplex _).map
            (restrictIncreasingComplex 𝒰 M)) n := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
      restrictIncreasingCochain]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  simp only [cechCohomologyIso, cohomologyIso, Iso.trans_hom, CategoryTheory.Functor.mapIso_hom,
    Iso.symm_hom, asIso_hom]
  rw [← key]
  exact ((reassoc_of% e) _).trans rfl

end Cochains

end Langlands.AlgebraicGeometry.Modules.CechResolution.AllSeq

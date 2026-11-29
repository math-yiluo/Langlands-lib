import WeilConjectures.CategoryTheory.DerivedCategory.ProjectiveSingleCoyoneda
import WeilConjectures.CategoryTheory.DerivedCategory.MapDerivedCategoryReflectsIso
import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.MapDerivedCategory
import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.Comp
import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.Adjunction
import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.Triangulated
import WeilConjectures.Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.Algebra.Category.ModuleCat.Projective

/-!
# Detecting isomorphisms after a right derived sections functor

Let `A` be an abelian category with K-injective resolutions, `R` a ring, and `E ⊣ H` an
adjunction between `R`-modules and `A` whose left adjoint `E : ModuleCat R ⥤ A` is exact. Put
`P = E(R)`. The right derived functor `RH` satisfies `Hⁿ(RH W) ≅ Hom(P[0], W⟦n⟧)`, naturally in
`W` (`Langlands.CategoryTheory.shiftFunctorCompPreadditiveCoyonedaSingleLeftAdjointIso`).
Consequently a morphism `φ : W₁ ⟶ W₂` of `D(A)` becomes invertible after `RH` as soon as
post-composition with `φ⟦n⟧` is bijective on `Hom(P[0], W₁⟦n⟧)` for every `n`
(`Langlands.CategoryTheory.isIso_rightDerivedFunctor_map_of_bijective`).

The same conclusion holds for every additive functor `G : A ⥤ ModuleCat R'` whose underlying
functor to abelian groups is isomorphic to that of `H`
(`Langlands.CategoryTheory.isIso_rightDerivedFunctor_map_of_forget₂Iso`): the forgetful functor
to abelian groups is exact and faithful, so it reflects isomorphisms of derived categories.
-/

noncomputable section

namespace Langlands.CategoryTheory

open _root_.CategoryTheory Limits Opposite Abelian

universe v u

section Detection

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{v} A]
  [HasKInjectiveResolutions A]
  {R : Type v} [Ring R] [HasDerivedCategory.{v} (ModuleCat.{v} R)]
  (E : ModuleCat.{v} R ⥤ A) (H : A ⥤ ModuleCat.{v} R) [E.Additive] [H.Additive]
  [PreservesFiniteLimits E] [PreservesFiniteColimits E] (adj : E ⊣ H)

local instance : Projective (ModuleCat.of R R) :=
  ModuleCat.projective_of_free (Module.Basis.singleton Unit R)

/-- For an adjunction `E ⊣ H` with `E : ModuleCat R ⥤ A` exact, the functor
`W ↦ Hom(E(R)[0], W⟦n⟧)` to abelian groups is `W ↦ Hⁿ(RH W)`. -/
def shiftFunctorCompPreadditiveCoyonedaSingleLeftAdjointIso (n : ℤ) :
    shiftFunctor (DerivedCategory A) n ⋙ preadditiveCoyoneda.obj
        (op ((DerivedCategory.singleFunctor A 0).obj (E.obj (ModuleCat.of R R)))) ≅
      H.rightDerivedFunctor ⋙ DerivedCategory.homologyFunctor (ModuleCat.{v} R) n ⋙
        forget₂ (ModuleCat.{v} R) AddCommGrpCat :=
  Functor.isoWhiskerLeft (shiftFunctor _ n)
      (preadditiveCoyoneda.mapIso ((E.mapDerivedCategorySingleFunctor 0).app _).op ≪≫
        adj.mapDerivedCategoryRightDerivedAdjunction.preadditiveCoyonedaObjIso
          ((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).obj (ModuleCat.of R R))) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (H.rightDerivedFunctor.commShiftIso n) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _
      (DerivedCategory.shiftFunctorCompPreadditiveCoyonedaObjSingleFunctorZeroIso
        (ModuleCat.of R R) n) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerLeft _ (ModuleCat.preadditiveCoyonedaObjSelfIso R)

include adj in
/-- **Detection by morphisms from `E(R)[0]`.** If post-composition with `φ⟦n⟧` is bijective on
`Hom(E(R)[0], W₁⟦n⟧)` for every `n`, then `RH φ` is an isomorphism. -/
theorem isIso_rightDerivedFunctor_map_of_bijective {W₁ W₂ : DerivedCategory A} (φ : W₁ ⟶ W₂)
    (hφ : ∀ n : ℤ, Function.Bijective
      (fun c : (DerivedCategory.singleFunctor A 0).obj (E.obj (ModuleCat.of R R)) ⟶ W₁⟦n⟧ ↦
        c ≫ φ⟦n⟧')) :
    IsIso (H.rightDerivedFunctor.map φ) := by
  rw [DerivedCategory.isIso_iff]
  intro n
  have h₁ : IsIso ((shiftFunctor (DerivedCategory A) n ⋙ preadditiveCoyoneda.obj
      (op ((DerivedCategory.singleFunctor A 0).obj (E.obj (ModuleCat.of R R))))).map φ) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    exact hφ n
  have h₂ := (NatIso.isIso_map_iff
    (shiftFunctorCompPreadditiveCoyonedaSingleLeftAdjointIso E H adj n) φ).1 h₁
  simp only [Functor.comp_map] at h₂
  exact isIso_of_reflects_iso _ (forget₂ (ModuleCat.{v} R) AddCommGrpCat)

end Detection

section Transfer

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{v} A]
  [HasKInjectiveResolutions A]
  {R R' : Type v} [Ring R] [Ring R'] [HasDerivedCategory.{v} (ModuleCat.{v} R)]
  [HasDerivedCategory.{v} (ModuleCat.{v} R')] [HasDerivedCategory.{v} AddCommGrpCat.{v}]
  (H : A ⥤ ModuleCat.{v} R) (G : A ⥤ ModuleCat.{v} R') [H.Additive] [G.Additive]

/-- Let `G` and `H` be additive functors to modules whose underlying functors to abelian groups
are isomorphic. If `RH φ` is an isomorphism, so is `RG φ`. -/
theorem isIso_rightDerivedFunctor_map_of_forget₂Iso
    (e : G ⋙ forget₂ (ModuleCat.{v} R') AddCommGrpCat ≅ H ⋙ forget₂ (ModuleCat.{v} R) AddCommGrpCat)
    {W₁ W₂ : DerivedCategory A} (φ : W₁ ⟶ W₂) (hφ : IsIso (H.rightDerivedFunctor.map φ)) :
    IsIso (G.rightDerivedFunctor.map φ) := by
  have h₁ : IsIso ((H ⋙ forget₂ (ModuleCat.{v} R) AddCommGrpCat).rightDerivedFunctor.map φ) := by
    rw [NatIso.isIso_map_iff (Functor.rightDerivedFunctorCompMapDerivedCategoryIso H
      (forget₂ (ModuleCat.{v} R) AddCommGrpCat)) φ]
    simp only [Functor.comp_map]
    infer_instance
  have h₂ := (NatIso.isIso_map_iff (Functor.rightDerivedFunctorNatIso e) φ).2 h₁
  rw [NatIso.isIso_map_iff (Functor.rightDerivedFunctorCompMapDerivedCategoryIso G
    (forget₂ (ModuleCat.{v} R') AddCommGrpCat)) φ] at h₂
  simp only [Functor.comp_map] at h₂
  exact isIso_of_reflects_iso _ (forget₂ (ModuleCat.{v} R') AddCommGrpCat).mapDerivedCategory

end Transfer

end Langlands.CategoryTheory

import Langlands.MathlibBase
import Langlands.CategoryTheory.TriangulatedAdjunctionUnitIso
import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.Adjunction
import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.MapDerivedCategoryProjectionFlat
import WeilConjectures.CategoryTheory.HomotopyCategory.Adjunction

/-! # The derived unit at an object whose image is acyclic -/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace Langlands.Adjunction

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [Abelian.HasKInjectiveResolutions D]
  [HasInjectiveResolutions D] [EnoughInjectives D]
  {L : C ⥤ D} {R : D ⥤ C} [L.Additive] [R.Additive]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L] (adj : L ⊣ R)

/-- Let `adj : L ⊣ R` be an adjunction with `L` exact, and let `X` be an object such that the
unit `X ⟶ R (L X)` is an isomorphism and `L X` is `R`-acyclic. Then the unit of the derived
adjunction `L.mapDerivedCategory ⊣ R.rightDerivedFunctor` is an isomorphism at `X` placed in
degree `0`. -/
theorem unitIsoLocus_mapDerivedCategoryRightDerivedAdjunction_singleFunctor (X : C)
    (hX : unitIsoLocus adj X) (hLX : R.rightAcyclic (L.obj X)) :
    unitIsoLocus adj.mapDerivedCategoryRightDerivedAdjunction
      ((DerivedCategory.singleFunctor C 0).obj X) := by
  have hX : IsIso (adj.unit.app X) := hX
  change IsIso (adj.mapDerivedCategoryRightDerivedAdjunction.unit.app
    ((DerivedCategory.singleFunctor C 0).obj X))
  have : PreservesFiniteLimits R := by
    have := adj.rightAdjoint_preservesLimits
    infer_instance
  let K : CochainComplex C ℤ := (CochainComplex.singleFunctor C 0).obj X
  let Y : HomotopyCategory C (ComplexShape.up ℤ) := (HomotopyCategory.quotient C _).obj K
  let e : (DerivedCategory.singleFunctor C 0).obj X ≅ DerivedCategory.Qh.obj Y :=
    (DerivedCategory.singleFunctorIsoCompQ C 0).app X ≪≫
      (DerivedCategory.quotientCompQhIso C).symm.app K
  refine (NatTrans.isIso_app_iff_of_iso _ e).2 ?_
  -- the underived unit is an isomorphism on the complex `K`
  have hunit : IsIso ((adj.mapHomologicalComplex (ComplexShape.up ℤ)).unit.app K) := by
    have : ∀ n, IsIso (((adj.mapHomologicalComplex (ComplexShape.up ℤ)).unit.app K).f n) := by
      intro n
      change IsIso (adj.unit.app (K.X n))
      by_cases hn : n = 0
      · subst hn
        exact (NatTrans.isIso_app_iff_of_iso adj.unit
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X).symm).1 hX
      · have hz := HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 X n hn
        exact isIso_of_source_target_iso_zero _ hz.isoZero ((L ⋙ R).map_isZero hz).isoZero
    exact HomologicalComplex.Hom.isIso_of_components _
  -- the right derived functor is computed by `L K`
  let T : CochainComplex D ℤ := (L.mapHomologicalComplex (ComplexShape.up ℤ)).obj K
  have hT : ∀ n, R.rightAcyclic (T.X n) := by
    intro n
    change R.rightAcyclic (L.obj (K.X n))
    by_cases hn : n = 0
    · subst hn
      exact R.rightAcyclic.prop_of_iso
        (L.mapIso (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X).symm) hLX
    · exact R.rightAcyclic.prop_of_isZero
        (L.map_isZero (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 X n hn))
  have : T.IsStrictlyGE 0 := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro i hi
    exact L.map_isZero (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 X i
      (by lia))
  have hβ := R.isIso_rightDerivedFunctorUnit_app_of_isStrictlyGE T 0 hT
  have hfac := (adj.mapHomotopyCategory (ComplexShape.up ℤ)).derivedη_fac_app
    (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))
    L.mapDerivedCategoryFactorsh.hom R.rightDerivedFunctorUnit Y
  have h₁ : IsIso ((adj.mapHomotopyCategory (ComplexShape.up ℤ)).unit.app Y) := by
    rw [Adjunction.mapHomotopyCategory_unit_app_quotient]
    infer_instance
  have h₂ : IsIso (DerivedCategory.Qh.map
      ((adj.mapHomotopyCategory (ComplexShape.up ℤ)).unit.app Y) ≫
      R.rightDerivedFunctorUnit.app ((L.mapHomotopyCategory (ComplexShape.up ℤ)).obj Y)) := by
    have : IsIso (R.rightDerivedFunctorUnit.app
        ((L.mapHomotopyCategory (ComplexShape.up ℤ)).obj Y)) := hβ
    infer_instance
  rw [← hfac] at h₂
  have h₃ : IsIso (adj.mapDerivedCategoryRightDerivedAdjunction.unit.app
      (DerivedCategory.Qh.obj Y) ≫
      R.rightDerivedFunctor.map (L.mapDerivedCategoryFactorsh.hom.app Y)) := h₂
  exact IsIso.of_isIso_comp_right _
    (R.rightDerivedFunctor.map (L.mapDerivedCategoryFactorsh.hom.app Y))

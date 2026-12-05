import Langlands.Correspondence.Laumon.PointUnitScalarStatement
import Langlands.Correspondence.Laumon.PointUnitEnd
import Langlands.CategoryTheory.UnitEndRightAction
import WeilConjectures.CategoryTheory.DerivedCategory.Monoidal.ShiftUnitor
import WeilConjectures.CategoryTheory.DerivedCategory.FlatModel
import WeilConjectures.CategoryTheory.GrothendieckAbelian.Monoidal.TensorColimits
import WeilConjectures.CategoryTheory.ModuleObjects.DerivedCategory

/-!
# Endomorphisms of the unit at a point act on all stalk cohomology by their scalar

This module proves `PointUnitScalarStatement` (theorem `pointUnitScalarAction`). Let
`π : Spec F ⟶ Spec ℤ` and let `s` be an endomorphism of the unit `𝟙` of the derived category of
`Λ`-module objects on `Spec F`.

* `pointSectionsHomEquiv` identifies the `n`-th stalk cohomology of a complex `C` with the
  morphisms `Lπ^*(Λ[-n]) ⟶ C`. Under it, the map induced by `h : C ⟶ C'` is composition with `h`
  (`pointSectionsHomEquiv_pointComplexMap`), and a scalar `c ∈ Γ Λ` acts by precomposition with
  `pointUnitScalar n c` (`pointSectionsHomEquiv_smul`).
* `Lπ^*(Λ[-0]) ≅ 𝟙` (`pointUnitIso`). Evaluated at the class of this isomorphism, the
  degree-zero hypothesis says that `s` is `pointUnitScalar 0 c` transported along `pointUnitIso`
  (`pointUnitIso_hom_comp_eq`).
* The action `(ρ_ C).inv ≫ C ◁ s ≫ (ρ_ C).hom` of `s` commutes with all morphisms. On
  `𝟙⟦m⟧` it is `s⟦m⟧'`, because the derived tensor product commutes with shifts compatibly
  with the right unitor of `𝟙` (weil-conjectures' `DerivedCategory.rightUnitor_commShift` and
  `DerivedCategory.commShift₂CurriedTensor`). The generic statement is
  `Langlands.CategoryTheory.comp_rightUnitor_whiskerLeft_conj_of_shift`. Hence, for
  `v : Lπ^*(Λ[-n]) ⟶ C`, `v` followed by the action of `s` is `pointUnitScalar n c` followed by
  `v` (`comp_rightUnitor_whiskerLeft_pointUnit`).
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {F : Type u} [CommRing F]

/-- Under `pointSectionsHomEquiv`, the map induced on stalk cohomology by `h : P ⟶ P'` is the
composition with `h`. -/
theorem pointSectionsHomEquiv_pointComplexMap (n : ℤ)
    {P P' : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (Spec (.of F))) Ab.{u + 1})
      (condensedRingObj Λ (Spec (.of F))))} (h : P ⟶ P')
    (y : (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).obj
        ((condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.obj
          (R((toSpecZ (Spec (.of F)))_*⟦Λ⟧).obj P))) :
    pointSectionsHomEquiv Λ n P'
        (((DerivedCategory.homologyFunctor _ n).map (pointComplexMap Λ h)).hom y) =
      pointSectionsHomEquiv Λ n P y ≫ h := by
  refine (pointSectionsHomEquiv_map Λ n (R((toSpecZ (Spec (.of F)))_*⟦Λ⟧).map h) y).trans ?_
  rw [← Adjunction.homEquiv_naturality_right, Equiv.symm_apply_apply]

/-- `Lπ^*(Λ[-0]) ≅ 𝟙` on the point `Spec F`: the composite of `pointUnitShiftIso` in degree `0`,
the identification of the shift by `-0` with the identity, and `Λ_P[0] ≅ 𝟙`
(weil-conjectures' `DerivedCategory.singleFunctorObjUnitIso`). -/
def pointUnitIso :
    L((toSpecZ (Spec (.of F)))^*⟦Λ⟧).obj (specZUnitShift Λ 0) ≅
      𝟙_ (DerivedCategory (CategoryTheory.Mod
        (Sheaf (Scheme.ProEt.topology (Spec (.of F))) Ab.{u + 1})
        (condensedRingObj Λ (Spec (.of F))))) :=
  pointUnitShiftIso Λ 0 ≪≫ (shiftFunctorZero' _ (-0 : ℤ) neg_zero).app _ ≪≫
    DerivedCategory.singleFunctorObjUnitIso (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (Spec (.of F))) Ab.{u + 1}) (condensedRingObj Λ (Spec (.of F))))

/-- `Lπ^*(Λ[-n]) ≅ Lπ^*(Λ[-0])⟦-n⟧` on the point `Spec F`, from `Λ[-n] = Λ[-0]⟦-n⟧` and the
commutation of `Lπ^*` with shifts. -/
def pointUnitShiftComparison (n : ℤ) :
    L((toSpecZ (Spec (.of F)))^*⟦Λ⟧).obj (specZUnitShift Λ n) ≅
      (shiftFunctor _ (-n)).obj (L((toSpecZ (Spec (.of F)))^*⟦Λ⟧).obj (specZUnitShift Λ 0)) :=
  L((toSpecZ (Spec (.of F)))^*⟦Λ⟧).mapIso
      ((shiftFunctorAdd' _ (-0 : ℤ) (-n) (-n) (by simp)).app _) ≪≫
    (L((toSpecZ (Spec (.of F)))^*⟦Λ⟧).commShiftIso (-n)).app _

/-- `pointUnitShiftComparison` carries the multiplication by `c` on `Lπ^*(Λ[-n])` to the shift by
`-n` of the multiplication by `c` on `Lπ^*(Λ[-0])`. -/
theorem pointUnitShiftComparison_hom_comp (n : ℤ) (c : MonObj.Γ Λ) :
    (pointUnitShiftComparison (F := F) Λ n).hom ≫
        (shiftFunctor _ (-n)).map (pointUnitScalar 0 c) =
      pointUnitScalar n c ≫ (pointUnitShiftComparison (F := F) Λ n).hom := by
  simp only [pointUnitShiftComparison, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
    Category.assoc]
  rw [← Functor.commShiftIso_hom_naturality, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
  congr 2
  exact ((shiftFunctorAdd' _ (-0 : ℤ) (-n) (-n) (by simp)).hom.naturality _).symm

/-- If `s` is the multiplication by `c` transported along `pointUnitIso`, then for every complex
`C` and every `v : Lπ^*(Λ[-n]) ⟶ C`, `v` followed by the action `(ρ_ C).inv ≫ C ◁ s ≫ (ρ_ C).hom`
of `s` on `C` is the multiplication by `c` on `Lπ^*(Λ[-n])` followed by `v`. -/
theorem comp_rightUnitor_whiskerLeft_pointUnit
    (s : 𝟙_ (DerivedCategory (CategoryTheory.Mod
        (Sheaf (Scheme.ProEt.topology (Spec (.of F))) Ab.{u + 1})
        (condensedRingObj Λ (Spec (.of F))))) ⟶ 𝟙_ _)
    (c : MonObj.Γ Λ)
    (hs : (pointUnitIso Λ).hom ≫ s = pointUnitScalar 0 c ≫ (pointUnitIso Λ).hom)
    (n : ℤ)
    (C : DerivedCategory (CategoryTheory.Mod
        (Sheaf (Scheme.ProEt.topology (Spec (.of F))) Ab.{u + 1})
        (condensedRingObj Λ (Spec (.of F)))))
    (v : L((toSpecZ (Spec (.of F)))^*⟦Λ⟧).obj (specZUnitShift Λ n) ⟶ C) :
    v ≫ (ρ_ C).inv ≫ C ◁ s ≫ (ρ_ C).hom = pointUnitScalar n c ≫ v :=
  Langlands.CategoryTheory.comp_rightUnitor_whiskerLeft_conj_of_shift s (-n)
    (iT := DerivedCategory.commShiftTensorRight (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (Spec (.of F))) Ab.{u + 1}) (condensedRingObj Λ (Spec (.of F))))
      (𝟙_ _))
    (iS := Functor.CommShift₂.commShift_flip_map
      (self := DerivedCategory.commShift₂CurriedTensor (CategoryTheory.Mod
        (Sheaf (Scheme.ProEt.topology (Spec (.of F))) Ab.{u + 1})
        (condensedRingObj Λ (Spec (.of F))))) s)
    (DerivedCategory.rightUnitor_commShift (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (Spec (.of F))) Ab.{u + 1}) (condensedRingObj Λ (Spec (.of F))))
      (-n))
    (pointUnitIso Λ) (pointUnitScalar 0 c) hs
    (pointUnitShiftComparison Λ n) (pointUnitScalar n c)
    (pointUnitShiftComparison_hom_comp Λ n c) v

/-- The degree-zero hypothesis of `PointUnitScalarStatement` determines `s` on `𝟙`: through
`pointUnitIso`, `s` is the multiplication by `c`. -/
theorem pointUnitIso_hom_comp_eq
    (s : 𝟙_ (DerivedCategory (CategoryTheory.Mod
        (Sheaf (Scheme.ProEt.topology (Spec (.of F))) Ab.{u + 1})
        (condensedRingObj Λ (Spec (.of F))))) ⟶ 𝟙_ _)
    (c : MonObj.Γ Λ)
    (hs : ∀ v, ((DerivedCategory.homologyFunctor _ 0).map (pointComplexMap Λ s)).hom v = c • v) :
    (pointUnitIso Λ).hom ≫ s = pointUnitScalar 0 c ≫ (pointUnitIso Λ).hom := by
  have e := AddEquiv.apply_symm_apply (pointSectionsHomEquiv Λ 0 _) (pointUnitIso (F := F) Λ).hom
  refine (congrArg (· ≫ s) e.symm).trans ?_
  refine (pointSectionsHomEquiv_pointComplexMap Λ 0 s _).symm.trans ?_
  refine (congrArg (pointSectionsHomEquiv Λ 0 _) (hs _)).trans ?_
  refine (pointSectionsHomEquiv_smul Λ 0 _ c _).trans ?_
  exact congrArg (pointUnitScalar (F := F) 0 c ≫ ·) e

/-- **Endomorphisms of the unit at a point act on all stalk cohomology by their degree-zero
scalar** (`PointUnitScalarStatement`). Under `pointSectionsHomEquiv`, both sides of the equation
in degree `n` become morphisms `Lπ^*(Λ[-n]) ⟶ C`, which `comp_rightUnitor_whiskerLeft_pointUnit`
identifies, given `pointUnitIso_hom_comp_eq`. -/
theorem pointUnitScalarAction : PointUnitScalarStatement.{u} := by
  intro Λ _ _ F _ s c hs C n y
  apply (pointSectionsHomEquiv Λ n C).injective
  refine (pointSectionsHomEquiv_pointComplexMap Λ n _ y).trans ?_
  refine Eq.trans ?_ (pointSectionsHomEquiv_smul Λ n C c y).symm
  exact comp_rightUnitor_whiskerLeft_pointUnit Λ s c (pointUnitIso_hom_comp_eq Λ s c hs) n C _

end Langlands.Henniart.Laumon

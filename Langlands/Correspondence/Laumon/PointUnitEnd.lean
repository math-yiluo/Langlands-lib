import Langlands.Correspondence.Laumon.PointStalkHom
import Langlands.CategoryTheory.SingleFlatNaturality
import Langlands.CategoryTheory.ProjectiveSingleHomology
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.IntegralLisseLocalStructureAux
import WeilConjectures.CategoryTheory.ModuleObjects.RegularEndBijective
import WeilConjectures.WeilObject.Sheaf.Stalk
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.SepClosedProjective

/-!
# The unit on a separably closed point

Let `π : P = Spec F ⟶ Spec ℤ` be the structure map of a point. The complex `Lπ^*(Λ[-n])` is
isomorphic to the regular module `Λ_P` placed in degree `n`, compatibly with the multiplications
by the constant scalars `s ∈ Γ Λ` (`pointUnitShiftIso`). For `F` separably closed every
endomorphism of `Lπ^*(Λ[-n])` is the multiplication by a constant scalar, and `Hⁿ` is bijective on
the morphisms out of `Lπ^*(Λ[-n])`, the regular module being projective.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- The derived pullback of the regular module placed in degree zero. -/
def derivedUpperStarSingleRegularIso {X Y : Scheme.{u}} (g : Y ⟶ X) :
    L((g)^*⟦Λ⟧).obj ((DerivedCategory.singleFunctor _ 0).obj
        (Mod.regular (condensedRingObj Λ X))) ≅
      (DerivedCategory.singleFunctor _ 0).obj (Mod.regular (condensedRingObj Λ Y)) :=
  Functor.leftDerivedFunctorSingleFunctorIsoOfFlat ((g)^*⟦Λ⟧) (ObjectProperty.prop_unit _) ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso (upperStarRegularIso Λ g)

/-- Under `L(g^*)(Λ_X[0]) ≅ Λ_Y[0]`, the derived pullback sends the multiplication by a constant
scalar `s` to the multiplication by `s`. -/
theorem derivedUpperStarSingleRegularIso_inv_comp_map {X Y : Scheme.{u}} (g : Y ⟶ X)
    (s : MonObj.Γ Λ) :
    (derivedUpperStarSingleRegularIso Λ g).inv ≫
        L((g)^*⟦Λ⟧).map ((DerivedCategory.singleFunctor _ 0).map
          (Mod.regularEndRingHom (condensedRingScalarSections Λ X s)).asHom) =
      (DerivedCategory.singleFunctor _ 0).map
          (Mod.regularEndRingHom (condensedRingScalarSections Λ Y s)).asHom ≫
        (derivedUpperStarSingleRegularIso Λ g).inv := by
  have hflat := Langlands.CategoryTheory.leftDerivedFunctorSingleFunctorIsoOfFlat_hom_naturality
    ((g)^*⟦Λ⟧) (ObjectProperty.prop_unit _) (ObjectProperty.prop_unit _)
    (Mod.regularEndRingHom (condensedRingScalarSections Λ X s)).asHom
  have hreg : (upperStarRegularIso Λ g).inv ≫ (g)^*⟦Λ⟧.map
        (Mod.regularEndRingHom (condensedRingScalarSections Λ X s)).asHom =
      (Mod.regularEndRingHom (condensedRingScalarSections Λ Y s)).asHom ≫
        (upperStarRegularIso Λ g).inv := by
    rw [← cancel_mono (upperStarRegularIso Λ g).hom, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
    exact upperStar_constRegularEnd Λ g s.hom
  simp only [derivedUpperStarSingleRegularIso, Iso.trans_inv, Category.assoc]
  rw [← cancel_mono (Functor.leftDerivedFunctorSingleFunctorIsoOfFlat _
    (ObjectProperty.prop_unit _)).hom, Category.assoc, Category.assoc, hflat,
    Iso.inv_hom_id_assoc]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact ((DerivedCategory.singleFunctor _ 0).map_comp _ _).symm.trans
    ((congrArg (DerivedCategory.singleFunctor _ 0).map hreg).trans
      ((DerivedCategory.singleFunctor _ 0).map_comp _ _))

variable {F : Type u} [CommRing F]

/-- `Lπ^*(Λ[-n]) ≅ Λ_P[0]⟦-n⟧` on the point `P = Spec F`. -/
def pointUnitShiftIso (n : ℤ) :
    L((toSpecZ (Spec (.of F)))^*⟦Λ⟧).obj (specZUnitShift Λ n) ≅
      (shiftFunctor _ (-n)).obj ((DerivedCategory.singleFunctor _ 0).obj
        (Mod.regular (condensedRingObj Λ (Spec (.of F))))) :=
  (L((toSpecZ (Spec (.of F)))^*⟦Λ⟧).commShiftIso (-n)).app _ ≪≫
    (shiftFunctor _ (-n)).mapIso (derivedUpperStarSingleRegularIso Λ (toSpecZ (Spec (.of F))))

/-- Under `pointUnitShiftIso`, the multiplication by a constant scalar `s` on `Lπ^*(Λ[-n])`
is the multiplication by `s` on `Λ_P[0]⟦-n⟧`. -/
theorem pointUnitShiftIso_inv_comp_map (n : ℤ) (s : MonObj.Γ Λ) :
    (pointUnitShiftIso (F := F) Λ n).inv ≫
        L((toSpecZ (Spec (.of F)))^*⟦Λ⟧).map ((shiftFunctor _ (-n)).map
          ((DerivedCategory.singleFunctor _ 0).map (specZScalars Λ s).unop.asHom)) =
      (shiftFunctor _ (-n)).map ((DerivedCategory.singleFunctor _ 0).map
          (Mod.regularEndRingHom (condensedRingScalarSections Λ (Spec (.of F)) s)).asHom) ≫
        (pointUnitShiftIso (F := F) Λ n).inv := by
  have hnat := (L((toSpecZ (Spec (.of F)))^*⟦Λ⟧).commShiftIso (-n)).inv.naturality
    ((DerivedCategory.singleFunctor _ 0).map (specZScalars Λ s).unop.asHom)
  have hreg := derivedUpperStarSingleRegularIso_inv_comp_map Λ (toSpecZ (Spec (.of F))) s
  simp only [Functor.comp_map] at hnat
  simp only [pointUnitShiftIso, Iso.trans_inv, Iso.app_inv, Functor.mapIso_inv, Category.assoc]
  rw [← hnat, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
  exact congrArg (fun z ↦ (shiftFunctor _ (-n)).map z ≫ _) hreg

variable {Λ}

/-- The constant scalars act on `Lπ^*(Λ[-n])` through `Lπ^*`. -/
abbrev pointUnitScalar (n : ℤ) (s : MonObj.Γ Λ) :
    L((toSpecZ (Spec (.of F)))^*⟦Λ⟧).obj (specZUnitShift Λ n) ⟶
      L((toSpecZ (Spec (.of F)))^*⟦Λ⟧).obj (specZUnitShift Λ n) :=
  L((toSpecZ (Spec (.of F)))^*⟦Λ⟧).map ((shiftFunctor _ (-n)).map
    ((DerivedCategory.singleFunctor _ 0).map (specZScalars Λ s).unop.asHom))

variable (Λ)

section SepClosed

variable {F : Type u} [Field F] [IsSepClosed F]

/-- On a separably closed point, every endomorphism of `Lπ^*(Λ[-n])` is the multiplication by a
constant scalar. -/
theorem exists_eq_pointUnitScalar (n : ℤ)
    (t : L((toSpecZ (Spec (.of F)))^*⟦Λ⟧).obj (specZUnitShift Λ n) ⟶
      L((toSpecZ (Spec (.of F)))^*⟦Λ⟧).obj (specZUnitShift Λ n)) :
    ∃ s : MonObj.Γ Λ, t = pointUnitScalar n s := by
  let j := pointUnitShiftIso (F := F) Λ n
  obtain ⟨s₀, hs₀⟩ := (shiftFunctor _ (-n)).map_surjective (j.inv ≫ t ≫ j.hom)
  obtain ⟨g, hg⟩ := (DerivedCategory.singleFunctor _ 0).map_surjective s₀
  have hE : Function.Bijective
      (Mod.regularEndRingHom.comp (condensedRingScalarSections Λ (Spec (.of F)))) :=
    (upperStarFromPoint (Spec (.of F))).bijective_regularEndRingHom_comp_mapFunctor Λ
      (Functor.FullyFaithful.ofFullyFaithful (upperStarFromPointMod Λ (Spec (.of F))))
  obtain ⟨s, hs⟩ := hE.2 (End.of g)
  refine ⟨s, ?_⟩
  have hgs : g = (Mod.regularEndRingHom (condensedRingScalarSections Λ (Spec (.of F)) s)).asHom :=
    (congrArg End.asHom hs).symm
  have ht : t = j.hom ≫ (j.inv ≫ t ≫ j.hom) ≫ j.inv := by simp
  rw [ht, ← hs₀, ← hg, hgs]
  apply (cancel_epi j.inv).1
  simp only [Iso.inv_hom_id_assoc]
  exact (pointUnitShiftIso_inv_comp_map Λ n s).symm

/-- On a separably closed point, `Hⁿ` is bijective on the morphisms out of `Lπ^*(Λ[-n])`. -/
theorem homologyFunctor_map_bijective_pointUnit (n : ℤ)
    (E : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (Spec (.of F)))
      Ab.{u + 1}) (condensedRingObj Λ (Spec (.of F))))) :
    Function.Bijective (fun v : L((toSpecZ (Spec (.of F)))^*⟦Λ⟧).obj (specZUnitShift Λ n) ⟶ E ↦
      (DerivedCategory.homologyFunctor _ n).map v) :=
  Langlands.CategoryTheory.homologyFunctor_map_bijective_of_iso_shift_single
    (Mod.regular (condensedRingObj Λ (Spec (.of F)))) n (pointUnitShiftIso Λ n) E

/-- `Hⁿ(Lπ^*(Λ[-n])) ≅ Λ_P`. -/
def homologyPointUnitIso (n : ℤ) :
    (DerivedCategory.homologyFunctor _ n).obj
        (L((toSpecZ (Spec (.of F)))^*⟦Λ⟧).obj (specZUnitShift Λ n)) ≅
      Mod.regular (condensedRingObj Λ (Spec (.of F))) :=
  (DerivedCategory.homologyFunctor _ n).mapIso (pointUnitShiftIso Λ n) ≪≫
    ((DerivedCategory.homologyFunctor _ 0).shiftIso (-n) n 0 (neg_add_cancel n)).app _ ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app _

end SepClosed

end Langlands.Henniart.Laumon

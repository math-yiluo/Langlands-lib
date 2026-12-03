import Langlands.Correspondence.Laumon.RegularHomComap
import Langlands.CategoryTheory.SingleFlatNaturality
import WeilConjectures.CategoryTheory.ModuleObjects.ExtendScalarsRegularEnd
import WeilConjectures.TraceFormula.PointFiberFunctorIntegral
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.CondensedOrdinaryCompactCohomology

/-!
# The derived extension of scalars of the regular module and the constant scalars

Let `a : Λ ⟶ Λ'` be a morphism of commutative condensed rings and `Y` a scheme. Under the
identification `T(Λ_Y[0]) ≅ Λ'_Y[0]` (`leftDerivedExtendScalarsSingleRegularIso`), the derived
extension of scalars `T` sends the multiplication by a constant scalar `s ∈ Γ Λ` on `Λ_Y[0]` to
the multiplication by its image `Γ(a)(s) ∈ Γ Λ'` on `Λ'_Y[0]`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

attribute [local instance] Langlands.Henniart.Laumon.isCommMonObj_condensedRingObj_symmetric

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

variable {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ] [IsCommMonObj Λ]
  [MonObj Λ'] [IsCommMonObj Λ'] (a : Λ ⟶ Λ') [IsMonHom a] (Y : Scheme.{u})

/-- The coefficient change sends the constant scalars `s ∈ Γ Λ` of `Λ_Y` to the constant scalars
`Γ(a)(s)` of `Λ'_Y`. -/
theorem Γ_map_coefficientMap_condensedRingScalarSections (s : MonObj.Γ Λ) :
    MonObj.Γ.map (coefficientMap a Y) (condensedRingScalarSections Λ Y s) =
      condensedRingScalarSections Λ' Y (MonObj.Γ.map a s) :=
  MonObj.Γ.map_map_mapFunctor (upperStarFromPoint Y) a s

/-- Under `T(Λ_Y[0]) ≅ Λ'_Y[0]`, the derived extension of scalars sends the multiplication by a
constant scalar `s` to the multiplication by `Γ(a)(s)`. -/
theorem leftDerivedExtendScalarsSingleRegularIso_inv_comp_map (s : MonObj.Γ Λ) :
    (leftDerivedExtendScalarsSingleRegularIso a Y).inv ≫
        (Mod.extendScalars (coefficientMap a Y)).leftDerivedFunctor.map
          ((DerivedCategory.singleFunctor _ 0).map
            (Mod.regularEndRingHom (condensedRingScalarSections Λ Y s)).asHom) =
      (DerivedCategory.singleFunctor _ 0).map
          (Mod.regularEndRingHom (condensedRingScalarSections Λ' Y (MonObj.Γ.map a s))).asHom ≫
        (leftDerivedExtendScalarsSingleRegularIso a Y).inv := by
  have hflat := Langlands.CategoryTheory.leftDerivedFunctorSingleFunctorIsoOfFlat_hom_naturality
    (Mod.extendScalars (coefficientMap a Y)) (ObjectProperty.prop_unit _)
    (ObjectProperty.prop_unit _)
    (Mod.regularEndRingHom (condensedRingScalarSections Λ Y s)).asHom
  have hreg := Mod.extendScalarsObjRegularIso_inv_comp_map (coefficientMap a Y)
    (condensedRingScalarSections Λ Y s)
  rw [Γ_map_coefficientMap_condensedRingScalarSections] at hreg
  simp only [leftDerivedExtendScalarsSingleRegularIso, Iso.trans_inv, Category.assoc]
  rw [← cancel_mono (Functor.leftDerivedFunctorSingleFunctorIsoOfFlat _
    (ObjectProperty.prop_unit _)).hom, Category.assoc, Category.assoc, hflat,
    Iso.inv_hom_id_assoc]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact ((DerivedCategory.singleFunctor _ 0).map_comp _ _).symm.trans
    ((congrArg (DerivedCategory.singleFunctor _ 0).map hreg).trans
      ((DerivedCategory.singleFunctor _ 0).map_comp _ _))

end Langlands.Henniart.Laumon

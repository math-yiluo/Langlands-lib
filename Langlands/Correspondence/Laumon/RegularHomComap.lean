import WeilConjectures.SixFunctors.ProEtale.ModuleObject.DerivedComplete.Separated
import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.SingleFlat
import WeilConjectures.SixFunctors.ProEtale.Adic.PadicIntModuleUpperStar
import WeilConjectures.CategoryTheory.ModuleObjects.ModuleRegularUnitIso
import WeilConjectures.CategoryTheory.ModuleObjects.Symmetric
import WeilConjectures.CategoryTheory.ModuleObjects.DerivedExtendScalars
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.ChangeOfCoefficients

/-!
# Morphisms from the regular module into a restriction of scalars

Let `a : Λ ⟶ Λ'` be a morphism of commutative condensed ring objects and `X` a scheme. The
derived extension of scalars along the coefficient map `Λ_X ⟶ Λ'_X` sends the regular module in
degree zero to the regular module in degree zero. By the derived adjunction between extension and
restriction of scalars, morphisms from the regular `Λ_X`-module in degree zero into the
restriction of scalars of a complex `W` of `Λ'_X`-modules are the morphisms from the regular
`Λ'_X`-module in degree zero into `W`. This transfers finiteness of such morphism groups.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

variable {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ] [IsCommMonObj Λ]
  [MonObj Λ'] [IsCommMonObj Λ'] (a : Λ ⟶ Λ') [IsMonHom a] (X : Scheme.{u})

/-- The commutativity of the coefficient ring object `Λ_X` for the braiding underlying the
symmetric monoidal structure of abelian sheaves on `X_proét`. The instance
`isCommMonObj_condensedRingObj` is stated for the braided structure `sheafBraidedCategory`,
which instance search does not identify with the braiding of `sheafSymmetricCategory`; the two
braidings agree by definition. -/
theorem isCommMonObj_condensedRingObj_symmetric (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj Λ] [IsCommMonObj Λ] (X : Scheme.{u}) :
    @IsCommMonObj (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) _ _
      SymmetricCategory.toBraidedCategory (condensedRingObj Λ X) _ :=
  ⟨(isCommMonObj_condensedRingObj Λ X).mul_comm⟩

attribute [local instance] isCommMonObj_condensedRingObj_symmetric

/-- The derived extension of scalars of the regular module placed in degree zero. -/
def leftDerivedExtendScalarsSingleRegularIso :
    (Mod.extendScalars (coefficientMap a X)).leftDerivedFunctor.obj
        ((DerivedCategory.singleFunctor _ 0).obj (Mod.regular (condensedRingObj Λ X))) ≅
      (DerivedCategory.singleFunctor _ 0).obj (Mod.regular (condensedRingObj Λ' X)) :=
  Functor.leftDerivedFunctorSingleFunctorIsoOfFlat (Mod.extendScalars (coefficientMap a X))
      (ObjectProperty.prop_unit _) ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso (Mod.extendScalarsObjRegularIso (coefficientMap a X))

/-- Morphisms from the regular module in degree zero into a restriction of scalars are the
morphisms from the regular module in degree zero over the target ring. -/
def homSingleRegularComapEquiv
    (W : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ' X))) :
    ((DerivedCategory.singleFunctor _ 0).obj (Mod.regular (condensedRingObj Λ X)) ⟶
        (Mod.comap (coefficientMap a X)).mapDerivedCategory.obj W) ≃
      ((DerivedCategory.singleFunctor _ 0).obj (Mod.regular (condensedRingObj Λ' X)) ⟶ W) :=
  ((Mod.derivedExtendMapDerivedCategoryAdjunction (coefficientMap a X)).homEquiv _ _).symm.trans
    ((leftDerivedExtendScalarsSingleRegularIso a X).homCongr (Iso.refl W))

/-- If the morphisms from the regular module in degree zero into all shifts of `W` form finite
sets, so do the morphisms from any shift of the regular module in degree zero into the restriction
of scalars of `W`. -/
theorem finite_hom_shift_singleRegular_comap
    (W : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ' X)))
    (hW : ∀ j : ℤ, Finite
      ((DerivedCategory.singleFunctor _ 0).obj (Mod.regular (condensedRingObj Λ' X)) ⟶ W⟦j⟧))
    (b : ℤ) :
    Finite ((shiftFunctor _ b).obj
        ((DerivedCategory.singleFunctor _ 0).obj (Mod.regular (condensedRingObj Λ X))) ⟶
      (Mod.comap (coefficientMap a X)).mapDerivedCategory.obj W) :=
  Finite.of_equiv _ (((homSingleRegularComapEquiv a X (W⟦-b⟧)).symm.trans
    ((Iso.refl _).homCongr
      (((Mod.comap (coefficientMap a X)).mapDerivedCategory.commShiftIso (-b)).app W))).trans
    ((shiftEquiv _ b).toAdjunction.homEquiv _ _).symm)

end Langlands.Henniart.Laumon

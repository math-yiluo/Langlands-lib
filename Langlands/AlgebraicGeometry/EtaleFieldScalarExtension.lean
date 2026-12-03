import Langlands.MathlibBase
import WeilConjectures.SixFunctors.Etale.ScalarExtension.Basic
import WeilConjectures.SixFunctors.Etale.Derived.ExtendScalarsLowerStar
import WeilConjectures.SixFunctors.Etale.Derived.CoefficientChange
import WeilConjectures.CategoryTheory.DerivedCategory.Field.FieldComplexScalarExtension
import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.MapDerivedCategory

/-!
# Exact scalar extension of étale sheaves over fields

For a homomorphism of fields `φ : K →+* L`, extension of scalars
`Etale.sheafExtendScalars φ X` of étale sheaves of modules is exact: it is the
sheafification of sectionwise extension of scalars, and `L` is flat over `K`. Its left
derived functor therefore takes a sheaf placed in degree zero to the ordinary extension
of that sheaf placed in degree zero. Combined with the commutation of extension of
scalars with inverse image, the same holds for the inverse image of a sheaf.

## Main results

* `preservesFiniteLimits_etaleFieldScalarExtension`: extension of scalars along a field
  homomorphism preserves finite limits of étale sheaves.
* `etaleFieldScalarExtensionSingleIso`: the derived extension of a sheaf in degree zero
  is the ordinary extension in degree zero.
* `etaleFieldScalarExtensionUpperStarSingleIso`: the derived extension of `g^* F` in
  degree zero is `g^*` of the ordinary extension of `F`, in degree zero.
* `EtaleFieldScalarExtensionSingleStatement` and its proof `etaleFieldScalarExtensionSingle`.
-/

noncomputable section

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AlgebraicGeometry

variable {K L : Type (u + 1)} [Field K] [Field L] (φ : K →+* L)

/-- Extension of scalars of étale sheaves along a homomorphism of fields preserves finite
limits. -/
theorem preservesFiniteLimits_etaleFieldScalarExtension (X : Scheme.{u}) :
    PreservesFiniteLimits (Etale.sheafExtendScalars φ X) := by
  let M := ModuleCat.extendScalars.{u + 1, u + 1, u + 1} φ
  have : PreservesFiniteLimits M := DerivedCategory.fieldExtendScalarsLimits.{u + 1} φ
  have : PreservesFiniteLimits ((Functor.whiskeringRight X.Etaleᵒᵖ _ _).obj M) := by
    constructor
    intro J _ _
    infer_instance
  unfold Etale.sheafExtendScalars Sheaf.composeAndSheafify
  have := comp_preservesFiniteLimits
    ((Functor.whiskeringRight X.Etaleᵒᵖ _ _).obj M)
    (presheafToSheaf X.smallEtaleTopology (ModuleCat.{u + 1} L))
  exact comp_preservesFiniteLimits _ _

/-- The left derived functor of extension of scalars of étale sheaves along a field
homomorphism, applied to a sheaf placed in degree zero, is the ordinary extension of
scalars of that sheaf placed in degree zero. -/
def etaleFieldScalarExtensionSingleIso (X : Scheme.{u})
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} K)) :
    (Etale.sheafExtendScalars φ X).leftDerivedFunctor.obj
        ((DerivedCategory.singleFunctor _ 0).obj F) ≅
      (DerivedCategory.singleFunctor _ 0).obj ((Etale.sheafExtendScalars φ X).obj F) :=
  have := preservesFiniteLimits_etaleFieldScalarExtension φ X
  (Etale.sheafExtendScalars φ X).leftDerivedFunctorIsoMapDerivedCategory.app _ ≪≫
    ((Etale.sheafExtendScalars φ X).mapDerivedCategorySingleFunctor 0).app F

/-- For a morphism `g : Y ⟶ X` and an étale sheaf `F` of `K`-modules on `X`, the left
derived extension of scalars of `g^* F` placed in degree zero is `g^*` of the ordinary
extension of scalars of `F`, placed in degree zero. -/
def etaleFieldScalarExtensionUpperStarSingleIso {X Y : Scheme.{u}} (g : Y ⟶ X)
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} K)) :
    (Etale.sheafExtendScalars φ Y).leftDerivedFunctor.obj
        ((DerivedCategory.singleFunctor _ 0).obj
          ((Etale.upperStar (ModuleCat.{u + 1} K) g).obj F)) ≅
      (DerivedCategory.singleFunctor _ 0).obj
        ((Etale.upperStar (ModuleCat.{u + 1} L) g).obj
          ((Etale.sheafExtendScalars φ X).obj F)) :=
  etaleFieldScalarExtensionSingleIso φ Y _ ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso
      ((Etale.sheafExtendScalarsCompUpperStarIso φ g).app F).symm

/-- Derived extension of étale sheaves along a field homomorphism agrees with ordinary
extension of scalars on every sheaf placed in degree zero. -/
def EtaleFieldScalarExtensionSingleStatement : Prop :=
  ∀ (X : Scheme.{u}) (F : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} K)),
    Nonempty
      ((Etale.sheafExtendScalars φ X).leftDerivedFunctor.obj
          ((DerivedCategory.singleFunctor _ 0).obj F) ≅
        (DerivedCategory.singleFunctor _ 0).obj ((Etale.sheafExtendScalars φ X).obj F))

theorem etaleFieldScalarExtensionSingle :
    EtaleFieldScalarExtensionSingleStatement.{u} φ :=
  fun X F ↦ ⟨etaleFieldScalarExtensionSingleIso φ X F⟩

end Langlands.AlgebraicGeometry

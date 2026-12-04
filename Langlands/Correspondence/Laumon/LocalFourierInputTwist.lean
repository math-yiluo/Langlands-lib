import Langlands.Correspondence.Laumon.LocalFourierBaseChange
import Langlands.Correspondence.Laumon.LocalFourierInverse
import WeilConjectures.WeilSheaf.Native.Projection.AdicSheafTensorSquare
import WeilConjectures.SixFunctors.ProEtale.Adic.LisseLocallyFree
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.LocallyFreeTensor
import WeilConjectures.CategoryTheory.DerivedCategory.FlatModel
import WeilConjectures.FromJoel.Algebra.Homology.BifunctorSingle

/-!
# The local Fourier input of a tensor product with a pulled-back lisse sheaf

For an arithmetic lisse sheaf `V` on the punctured origin trait and a lisse sheaf `G` on
`Spec k`, the local Fourier input complex of the lisse tensor product of `V` with the pullback
of `G` is isomorphic to the derived tensor product of the input complex of `V` with the derived
pullback of the degree-zero complex of `G`. The comparison uses that a lisse sheaf is locally
free, so that the derived tensor product of two complexes in degree zero, one of them locally
free, is computed in degree zero.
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

variable (ℓ : ℕ) [Fact ℓ.Prime]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

/-- For a locally free module object `P`, the derived tensor product of `N[0]` and `P[0]` is
`(N ⊗ P)[0]`. -/
def singleTensorSingleIsoOfLocallyFree {X : Scheme.{u}}
    (N P : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X))
    (hP : IsLocallyFree (condensedRingObj Λ X) P) :
    (DerivedCategory.singleFunctor _ 0).obj N ⊗ (DerivedCategory.singleFunctor _ 0).obj P ≅
      (DerivedCategory.singleFunctor _ 0).obj (N ⊗ P) :=
  tensorIso ((DerivedCategory.singleFunctorIsoCompQ _ 0).app N)
      ((DerivedCategory.singleFunctorIsoCompQ _ 0).app P) ≪≫
    DerivedCategory.QObjTensorQObjIsoOfKFlatRight
      ((HomologicalComplex.single _ (.up ℤ) 0).obj N) ((HomologicalComplex.single _ (.up ℤ) 0).obj P)
      ((CochainComplex.kFlat_single_obj_iff_flat P 0).2 hP.flat) ≪≫
    DerivedCategory.Q.mapIso
      ((CochainComplex.map₂HomologicalComplexFlipObjSingleIso (curriedTensor _) P).app _ ≪≫
        (HomologicalComplex.singleMapHomologicalComplex (tensorRight P) (.up ℤ) 0).app N) ≪≫
    ((DerivedCategory.singleFunctorIsoCompQ _ 0).app (N ⊗ P)).symm

/-- The derived pullback of a module object placed in degree zero is its pullback placed in
degree zero. -/
def leftDerivedUpperStarSingleIso {X Y : Scheme.{u}} (f : X ⟶ Y)
    (M : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) (condensedRingObj Λ Y)) :
    L((f)^*⟦Λ⟧).obj ((DerivedCategory.singleFunctor _ 0).obj M) ≅
      (DerivedCategory.singleFunctor _ 0).obj ((f)^*⟦Λ⟧.obj M) :=
  (leftDerivedUpperStarIsoMapDerivedCategory Λ f).app _ ≪≫
    ((f)^*⟦Λ⟧.mapDerivedCategorySingleFunctor 0).app _

variable {k : Type u} [Field k]

/-- The input complex of the tensor product of a lisse sheaf `V` on the punctured origin trait
with the pullback of a lisse sheaf `G` on `Spec k` is the tensor product of the input complex of
`V` with the derived pullback of the degree-zero complex of `G`. -/
def localFourierInputTensorIso (V : LocalFourierEndLisse k ℓ .zero)
    (G : LisseSheaf ℓ (Spec (.of k))) :
    localFourierInput ℓ (fieldLisseTensor ℓ V (G.upperStar ℓ (puncturedEndToBase k .zero))) ≅
      localFourierInput ℓ V ⊗
        L((puncturedEndToBase k .zero)^*⟦Λ⟧).obj (lisseComplex ℓ (Spec (.of k)) G).obj :=
  (DerivedCategory.singleFunctor _ 0).mapIso (condensedRelativeTensorIso ℓ _ V.obj _) ≪≫
    (singleTensorSingleIsoOfLocallyFree ℓ _ _
      (IsAdicLisseSheaf.isLocallyFree (G.upperStar ℓ (puncturedEndToBase k .zero)).property)).symm ≪≫
    whiskerLeftIso _
      ((DerivedCategory.singleFunctor _ 0).mapIso
        ((adicUpperStarCompCondensedModIso ℓ (puncturedEndToBase k .zero)).app G.obj) ≪≫
        (leftDerivedUpperStarSingleIso ℓ _ _).symm)

end Langlands.Henniart.Laumon

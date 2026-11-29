import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.FourierRealization
import WeilConjectures.WeilSheaf.LowerShriekIndependence

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.Functor

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime]
  [Fact (ringChar k ≠ ℓ)]

private abbrev nativeToCondensed (X : Over (Spec (.of k))) :=
  (WeilComplex.objectProperty k ℓ X.left).ι ⋙
    (ProEtaleWeilSheaf.derivedEquivCondensed k ℓ X.left).functor

private def nativeToCondensedFullyFaithful (X : Over (Spec (.of k))) :
    (nativeToCondensed ℓ X).FullyFaithful :=
  (WeilComplex.objectProperty k ℓ X.left).fullyFaithfulι.comp
    (ProEtaleWeilSheaf.derivedEquivCondensed k ℓ X.left).fullyFaithfulFunctor

private abbrev condensedDescent (X : Over (Spec (.of k))) :=
  (boundedConstructible (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X.left)).ι ⋙
    (geometricFiberWeilLowerStar (Profinite.padicAlgClRingObj ℓ) X.hom).mapDerivedCategory

variable {X Y : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]

private def realizationComparison (X : Over (Spec (.of k)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] :
    weilRealization k ℓ X ⋙ nativeToCondensed ℓ X ≅ condensedDescent ℓ X := by
  letI : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
  letI : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
  letI : QuasiCompact (X.left ↘ Spec (.of k)) := ‹QuasiCompact X.hom›
  letI : IsSeparated (X.left ↘ Spec (.of k)) := ‹IsSeparated X.hom›
  exact WeilComplex.finiteBaseNativeDescentComparison

/-- Realization on the geometric fibre with its Weil structure commutes with every integer
shift. -/
def weilRealizationShiftIso (X : Over (Spec (.of k)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] (n : ℤ) :
    shiftFunctor _ n ⋙ weilRealization k ℓ X ≅ weilRealization k ℓ X ⋙ shiftFunctor _ n := by
  apply ((nativeToCondensedFullyFaithful ℓ X).whiskeringRight _).preimageIso
  exact Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (realizationComparison ℓ X) ≪≫
    (condensedDescent ℓ X).commShiftIso n ≪≫
    Functor.isoWhiskerRight (realizationComparison ℓ X).symm _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ ((nativeToCondensed ℓ X).commShiftIso n).symm ≪≫
    (Functor.associator _ _ _).symm

/-- Inverse image of bounded constructible complexes commutes with Weil realization. -/
def weilRealizationUpperStarIso (f : X ⟶ Y) :
    boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ f ⋙ weilRealization k ℓ X ≅
      weilRealization k ℓ Y ⋙ WeilComplex.upperStar f.left := by
  let Λ := Profinite.padicAlgClRingObj.{u} ℓ
  let descentX := (geometricFiberWeilLowerStar Λ X.hom).mapDerivedCategory
  let descentY := (geometricFiberWeilLowerStar Λ Y.hom).mapDerivedCategory
  let comparison := Functor.mapDerivedCategoryCompIsoOfIso
    (upperStarCompGeometricFiberWeilLowerStarIso (upperStarWeilCompatible Λ f.left (Over.w f)))
  apply ((nativeToCondensedFullyFaithful ℓ X).whiskeringRight _).preimageIso
  exact Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (realizationComparison ℓ X) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (boundedConstructibleUpperStarCompatibility Λ ℓ f) descentX ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight
      (CondensedRing.leftDerivedUpperStarIsoMapDerivedCategory Λ f.left) descentX ≪≫ comparison) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (realizationComparison ℓ Y).symm _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (ProEtaleWeilSheaf.upperStarMapDerivedCategoryCompIso k ℓ f.left).symm ≪≫
      (Functor.associator _ _ _).symm) ≪≫
    (Functor.associator _ _ _).symm

/-- Compactly supported direct image computed in a compactification commutes with Weil
realization. -/
def weilRealizationLowerShriekIso (f : X ⟶ Y) [IsSeparated f.left]
    [LocallyOfFiniteType f.left] [QuasiCompact f.left] (c : Compactification f.left) :
    letI : LocallyOfFiniteType (Y.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType Y.hom›
    letI : QuasiCompact (Y.left ↘ Spec (.of k)) := ‹QuasiCompact Y.hom›
    letI : IsSeparated (Y.left ↘ Spec (.of k)) := ‹IsSeparated Y.hom›
    boundedConstructibleLowerShriekOfCompactification ℓ c ⋙ weilRealization k ℓ Y ≅
      weilRealization k ℓ X ⋙ WeilComplex.derivedLowerShriek k ℓ f.left := by
  letI : LocallyOfFiniteType (Y.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType Y.hom›
  letI : QuasiCompact (Y.left ↘ Spec (.of k)) := ‹QuasiCompact Y.hom›
  letI : IsSeparated (Y.left ↘ Spec (.of k)) := ‹IsSeparated Y.hom›
  let nativeComparison : WeilComplex.derivedLowerShriek k ℓ f.left ⋙ nativeToCondensed ℓ Y ≅
      nativeToCondensed ℓ X ⋙ weilRightDerivedLowerShriek (Profinite.padicAlgClRingObj ℓ) c
        (Over.w f) :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (WeilComplex.derivedLowerShriekCompιIso k ℓ c) _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (ProEtaleWeilSheaf.rightDerivedLowerShriekCompIso k ℓ f.left c) ≪≫
      (Functor.associator _ _ _).symm
  apply ((nativeToCondensedFullyFaithful ℓ Y).whiskeringRight _).preimageIso
  exact Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (realizationComparison ℓ Y) ≪≫
    boundedConstructibleLowerShriekOfCompactificationGeometricFiberWeilIso ℓ c ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (realizationComparison ℓ X).symm _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ nativeComparison.symm ≪≫
    (Functor.associator _ _ _).symm

/-- Extension by zero on bounded constructible complexes commutes with Weil realization. On
native Weil complexes it is computed as the compactly supported direct image along the open
immersion. -/
def weilRealizationOpenImmersionIso (j : X ⟶ Y) [IsOpenImmersion j.left] [QuasiCompact j.left] :
    letI : LocallyOfFiniteType (Y.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType Y.hom›
    letI : QuasiCompact (Y.left ↘ Spec (.of k)) := ‹QuasiCompact Y.hom›
    letI : IsSeparated (Y.left ↘ Spec (.of k)) := ‹IsSeparated Y.hom›
    boundedConstructibleOpenImmersionLowerShriek (Profinite.padicAlgClRingObj ℓ) ℓ j ⋙
      weilRealization k ℓ Y ≅ weilRealization k ℓ X ⋙ WeilComplex.derivedLowerShriek k ℓ j.left := by
  letI : LocallyOfFiniteType (Y.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType Y.hom›
  letI : QuasiCompact (Y.left ↘ Spec (.of k)) := ‹QuasiCompact Y.hom›
  letI : IsSeparated (Y.left ↘ Spec (.of k)) := ‹IsSeparated Y.hom›
  let Λ := Profinite.padicAlgClRingObj.{u} ℓ
  let descentY := (geometricFiberWeilLowerStar Λ Y.hom).mapDerivedCategory
  let e := geometricFiberWeilExtensionByZeroMapDerivedCategoryIso
    (upperStarWeilCompatible Λ j.left (Over.w j))
  let nativeOpen := Classical.choice
    (WeilComplex.nonempty_derivedLowerShriek_iso_extensionByZero (k₀ := k) (l := ℓ) j.left)
  refine ?_ ≪≫ Functor.isoWhiskerLeft _ nativeOpen.symm
  apply ((nativeToCondensedFullyFaithful ℓ Y).whiskeringRight _).preimageIso
  exact Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (realizationComparison ℓ Y) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (boundedConstructibleOpenImmersionLowerShriekCompatibility Λ ℓ j)
      descentY ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ e.symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (realizationComparison ℓ X).symm _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _
        (ProEtaleWeilSheaf.extensionByZeroMapDerivedCategoryCompIso k ℓ j.left).symm ≪≫
      (Functor.associator _ _ _).symm) ≪≫
    (Functor.associator _ _ _).symm

end Langlands.Henniart.Laumon


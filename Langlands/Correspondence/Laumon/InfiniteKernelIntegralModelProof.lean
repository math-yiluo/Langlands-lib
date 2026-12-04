import Langlands.AlgebraicGeometry.FiniteArtinSchreierComparison
import Langlands.Correspondence.Laumon.InfiniteKernelSourceRestriction
import Langlands.Correspondence.Laumon.IntegralArtinSchreierScalarChange
import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.OpenCover
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.DerivedComplete.Constructible
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.LowerStar
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.LocallyFreeConstructible
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.LowerShriek.Constructible

/-!
# The integral model of the kernel over `A × D'`

The integer-valued lift of the additive character defines a locally free
Artin–Schreier sheaf on the plane. Its extension by zero is constructible and
its complex in degree zero is derived complete. The rational and residue
comparisons of the character sheaf commute with this extension by zero.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory MonObj
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

set_option quotPrecheck false

section ExtensionByZero

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
variable (ℓ : ℕ) [Fact ℓ.Prime] (E : PadicAlgCl.FiniteIntermediateField ℓ)

set_option hygiene false in
local notation "Λ₀" => Profinite.padicIntegersRingObj ℓ E.1
set_option hygiene false in
local notation "ΛE" => Profinite.continuousMapRingObj E.1
set_option hygiene false in
local notation "ΛQ" => Profinite.padicAlgClRingObj ℓ
set_option hygiene false in
local notation "aE" => padicIntegersRingObjToContinuousMapRingObj ℓ E
set_option hygiene false in
local notation "aQ" => Profinite.padicSubfieldRingObjToPadicAlgCl ℓ E

private def rationalizationOpenImmersionShriekIso
    (B : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology U) Ab.{u + 1})
      (condensedRingObj Λ₀ U))) :
    (ladicRationalization ℓ E X).obj ((D((j)_!open⟦Λ₀⟧)).obj B) ≅
      (D((j)_!open⟦ΛQ⟧)).obj ((ladicRationalization ℓ E U).obj B) :=
  L(Mod.extendScalars (coefficientMap aQ X)).mapIso
      ((derivedOpenImmersionShriekIso aE j).app B) ≪≫
    (derivedOpenImmersionShriekIso aQ j).app
      (L(Mod.extendScalars (coefficientMap aE U)).obj B)

private theorem complete_nonnegative_openImmersionLowerShriek_single [IsNoetherian X]
    (M : Mod (Sheaf (Scheme.ProEt.topology U) Ab.{u + 1}) (condensedRingObj Λ₀ U))
    (hM : IsLocallyFree (condensedRingObj Λ₀ U) M) :
    let B := (D((j)_!open⟦Λ₀⟧)).obj ((DerivedCategory.singleFunctor _ 0).obj M)
    derivedCompleteIntegers ℓ E.1 X B ∧ B.IsGE 0 := by
  let F := CondensedRing.openImmersionLowerShriek Λ₀ j
  let e : (D((j)_!open⟦Λ₀⟧)).obj ((DerivedCategory.singleFunctor _ 0).obj M) ≅
      (DerivedCategory.singleFunctor _ 0).obj (F.obj M) :=
    (F.mapDerivedCategorySingleFunctor 0).app M
  have hC := isConstructibleModuleObject_openImmersionLowerShriek_obj Λ₀ j M
    hM.isConstructibleModuleObject
  have hB := boundedConstructible_singleFunctor_obj Λ₀ X 0 (F.obj M) hC
  have hGE : DerivedCategory.TStructure.t.IsGE
      ((DerivedCategory.singleFunctor _ 0).obj (F.obj M)) 0 := inferInstance
  exact ⟨derivedCompleteIntegers_of_boundedConstructible
      ((boundedConstructible _).prop_of_iso e.symm hB),
    DerivedCategory.TStructure.t.isGE_of_iso e.symm 0⟩

variable (T : Type) [TopologicalSpace T] [CommRing T] [IsTopologicalRing T]
  [DiscreteTopology T] [Finite T]

set_option hygiene false in
local notation "ΛT" => Profinite.continuousMapRingObj T
set_option hygiene false in
local notation "A" => ModuleCat.{u + 1} (ULift.{u + 1} T)
set_option hygiene false in
local notation "Φ" => finiteCoefficientModEquivalence
set_option hygiene false in
local notation "DΦ" => finiteCoefficientDerivedEquivalence
set_option hygiene false in
local notation "ν" => comparisonUpperStar A

private def finiteEtaleOriginSingleIso
    (M : Mod (Sheaf (Scheme.ProEt.topology U) Ab.{u + 1}) (condensedRingObj ΛT U))
    (N : Sheaf U.smallEtaleTopology A) (e : (Φ U T).functor.obj M ≅ (ν U).obj N) :
    (DΦ U T).functor.obj ((DerivedCategory.singleFunctor _ 0).obj M) ≅
      (D(ν U)).obj ((DerivedCategory.singleFunctor _ 0).obj N) :=
  ((Φ U T).functor.mapDerivedCategorySingleFunctor 0).app M ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso e ≪≫
    ((ν U).mapDerivedCategorySingleFunctor 0).symm.app N

private def finiteEtaleOriginShriekSingleIso
    (M : Mod (Sheaf (Scheme.ProEt.topology U) Ab.{u + 1}) (condensedRingObj ΛT U))
    (N : Sheaf U.smallEtaleTopology A) (e : (Φ U T).functor.obj M ≅ (ν U).obj N) :
    (DΦ X T).functor.obj ((D((j)_!open⟦ΛT⟧)).obj ((DerivedCategory.singleFunctor _ 0).obj M)) ≅
      (D(ν X)).obj ((DerivedCategory.singleFunctor _ 0).obj
        ((Etale.openImmersionLowerShriek A j).obj N)) :=
  (finiteCoefficientDerivedOpenImmersionLowerShriekIso T j).symm.app _ ≪≫
    (D(ProEtale.openImmersionLowerShriek A j)).mapIso (finiteEtaleOriginSingleIso T M N e) ≪≫
    (mapDerivedCategoryOpenImmersionLowerShriekComparisonUpperStarIso A j).symm.app _ ≪≫
    (D(ν X)).mapIso (((Etale.openImmersionLowerShriek A j).mapDerivedCategorySingleFunctor 0).app N)

end ExtensionByZero

section Kernel

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

set_option hygiene false in
local notation "P" => (fourierPlane k).left
set_option hygiene false in
local notation "XA" => 𝔸(PUnit.{u + 1}; (fourierDualCompletion k).left)
set_option hygiene false in
local notation "J" => infiniteKernelPlaneOpen k
set_option hygiene false in
local notation "pairing" => AffineSpace.stdPairing PUnit.{u + 1} (Spec (.of k))

local instance planeOverBase : (P).Over (Spec (.of k)) := ⟨(fourierPlane k).hom⟩

omit [Fintype k] in
private theorem isNoetherian_infiniteKernelSource : IsNoetherian XA := by
  have : IsNoetherian (fourierDualCompletion k).left :=
    isNoetherian_of_locallyOfFiniteType (fourierDualCompletion k).hom
  exact isNoetherian_of_locallyOfFiniteType (XA ↘ (fourierDualCompletion k).left)

variable (E : PadicAlgCl.FiniteIntermediateField ℓ)

set_option hygiene false in
local notation "O" => PadicAlgCl.integers ℓ E.1
set_option hygiene false in
local notation "T" => PadicAlgCl.integersResidueField ℓ E.1
set_option hygiene false in
local notation "Λ₀" => Profinite.padicIntegersRingObj ℓ E.1
set_option hygiene false in
local notation "ΛQ" => Profinite.padicAlgClRingObj ℓ
set_option hygiene false in
local notation "aT" => Profinite.padicIntegersRingObjToResidueField ℓ E.1

private abbrev integralCharacterSheaf (χ : AddChar k O) :=
  condensedArtinSchreierSheafOf Λ₀ k P (condensedIntegerCharacter ℓ E k χ) pairing

private abbrev integralKernel (χ : AddChar k O) :=
  (D((J)_!open⟦Λ₀⟧)).obj ((DerivedCategory.singleFunctor _ 0).obj (integralCharacterSheaf k ℓ E χ))

omit [Fact (ringChar k ≠ ℓ)] in
private theorem integralKernel_complete_nonnegative
    [Invertible (Fintype.card k : Γ (Profinite.padicIntegersRingObj.{u} ℓ E.1))]
    (χ : AddChar k O) :
    derivedCompleteIntegers ℓ E.1 XA (integralKernel k ℓ E χ) ∧
      (integralKernel k ℓ E χ).IsGE 0 :=
  have : IsNoetherian XA := isNoetherian_infiniteKernelSource k
  complete_nonnegative_openImmersionLowerShriek_single J ℓ E (integralCharacterSheaf k ℓ E χ)
    (Langlands.ProEtale.isLocallyFree_condensedArtinSchreierSheafOf (X := P) k
      (condensedIntegerCharacter ℓ E k χ) pairing)

omit [Fact (ringChar k ≠ ℓ)] in
private theorem nonempty_iso_integralKernel_residue
    [Invertible (Fintype.card k : Γ (Profinite.padicIntegersRingObj.{u} ℓ E.1))]
    [Invertible (Fintype.card k : ULift.{u + 1} T)] (χ : AddChar k O) :
    Nonempty ((finiteCoefficientDerivedEquivalence XA T).functor.obj
        (L(Mod.extendScalars (coefficientMap aT XA)).obj (integralKernel k ℓ E χ)) ≅
      (D(comparisonUpperStar (ModuleCat.{u + 1} (ULift.{u + 1} T)) XA)).obj
        ((DerivedCategory.singleFunctor _ 0).obj
          (infiniteFourierTorsionKernel k (ULift.{u + 1} T) (reduceIntegralAddChar ℓ E χ)))) := by
  let χT := (PadicAlgCl.integersResidue ℓ E.1).toMonoidHom.compAddChar χ
  obtain ⟨e⟩ := nonempty_iso_residue_artinSchreier (X := P) ℓ E χ pairing
  obtain ⟨eT⟩ := Langlands.ProEtale.nonempty_iso_finiteCoefficient_artinSchreierSheafOf
    (W := P) T k χT pairing
  let eJ := (derivedOpenImmersionShriekIso aT J).app
    ((DerivedCategory.singleFunctor _ 0).obj (integralCharacterSheaf k ℓ E χ))
  exact ⟨(finiteCoefficientDerivedEquivalence XA T).functor.mapIso
    (eJ ≪≫ (D((J)_!open⟦Profinite.continuousMapRingObj T⟧)).mapIso e) ≪≫
      finiteEtaleOriginShriekSingleIso J T _ _ eT⟩

private theorem nonempty_iso_integralKernel_rationalization
    [Invertible (Fintype.card k : Γ (Profinite.padicIntegersRingObj.{u} ℓ E.1))]
    (χ : AddChar k O) (ψ : AddChar k (PadicAlgCl ℓ))
    (hψ : ∀ x, algebraMap E.1 (PadicAlgCl ℓ) (χ x : E.1) = ψ x) :
    Nonempty ((ladicRationalization ℓ E XA).obj (integralKernel k ℓ E χ) ≅
      L((infiniteKernelSourceChart k)^*⟦ΛQ⟧).obj
        ((extendedFourierKernel k ℓ ψ).obj (𝟙_ _)).obj) := by
  let ψ' := E.1.subtype.toMonoidHom.compAddChar
    ((PadicAlgCl.integers ℓ E.1).subtype.toMonoidHom.compAddChar χ)
  have heq : ψ' = ψ := DFunLike.ext _ _ hψ
  obtain ⟨e⟩ := nonempty_iso_ladicRationalization_artinSchreier (X := P) ℓ E χ pairing
  have eQ : (ladicRationalization ℓ E P).obj
      ((DerivedCategory.singleFunctor _ 0).obj (integralCharacterSheaf k ℓ E χ)) ≅
      (arithmeticFourierKernel k ℓ ψ').obj := e
  exact ⟨rationalizationOpenImmersionShriekIso J ℓ E _ ≪≫
    (D((J)_!open⟦ΛQ⟧)).mapIso (eQ ≪≫ eqToIso (congrArg
      (fun z ↦ (arithmeticFourierKernel k ℓ z).obj) heq)) ≪≫
    (infiniteKernelSourceRestrictionIso ℓ ψ).symm⟩

end Kernel

/-- The extension by zero of the integral Artin–Schreier kernel gives a derived-complete model
with the required rationalization and étale residue. -/
theorem infiniteKernelIntegralModel : InfiniteKernelIntegralModelStatement.{u} := by
  intro k _ _ ℓ _ _ ψ hψ
  obtain ⟨E, χ, hχ, hq, hres⟩ := exists_integralAddChar ℓ ψ hψ
  have hq₀ : IsUnit (Fintype.card k : Γ (Profinite.padicIntegersRingObj.{u} ℓ E.1)) := by
    have h := hq.map (padicIntegersConstRingHom.{u} ℓ E)
    rwa [map_natCast] at h
  let := hq₀.invertible
  have hqT : IsUnit (Fintype.card k : ULift.{u + 1} (PadicAlgCl.integersResidueField ℓ E.1)) := by
    have h := hq.map (ULift.ringEquiv.symm.toRingHom.comp (PadicAlgCl.integersResidue ℓ E.1))
    rwa [map_natCast] at h
  let hT := hqT.invertible
  have hCG := integralKernel_complete_nonnegative k ℓ E χ
  refine ⟨E, integralKernel k ℓ E χ, 0, hT, reduceIntegralAddChar ℓ E χ, hCG.1, hCG.2, hres,
    ?_, ?_⟩
  · exact nonempty_iso_integralKernel_rationalization k ℓ E χ ψ hχ
  · exact nonempty_iso_integralKernel_residue k ℓ E χ

end Langlands.Henniart.Laumon

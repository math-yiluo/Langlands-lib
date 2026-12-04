import Langlands.AlgebraicGeometry.CondensedArtinSchreierScalarChange
import Langlands.Correspondence.Laumon.FourierRealization
import Langlands.Correspondence.Laumon.NearbyCycleCoefficients
import Langlands.Correspondence.Laumon.PadicAddCharIntegral
import WeilConjectures.AlgebraicGeometry.CondensedFourierKernelCoefficientComparison
import WeilConjectures.CategoryTheory.Abelian.ExactFunctorHigherDerivedVanishing
import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.SingleFlat
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.UniformExtBoundRational
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.PushResidueInputs
import WeilConjectures.TraceFormula.PointFiberFunctorIntegral

/-!
# Coefficient changes of an integral Artin–Schreier sheaf

An integral additive character gives a condensed Artin–Schreier sheaf of a
function. Its scalar extensions to the field of fractions and to the residue
field are the corresponding character sheaves. These comparisons also hold
for the derived scalar extensions of the sheaf placed in degree zero.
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

variable (ℓ : ℕ) [Fact ℓ.Prime] (E : PadicAlgCl.FiniteIntermediateField ℓ)

local notation "O" => PadicAlgCl.integers ℓ E.1
local notation "T" => PadicAlgCl.integersResidueField ℓ E.1
local notation "Λ₀" => Profinite.padicIntegersRingObj ℓ E.1
local notation "ΛE" => Profinite.continuousMapRingObj E.1
local notation "ΛT" => Profinite.continuousMapRingObj T
local notation "aE" => padicIntegersRingObjToContinuousMapRingObj ℓ E
local notation "aT" => Profinite.padicIntegersRingObjToResidueField ℓ E.1

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_pushHom_residue_regular {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsFinite f] [LocallyOfFinitePresentation f] :
    IsIso ((pushHom aT f).app (Mod.regular (condensedRingObj Λ₀ X))) := by
  obtain ⟨ϖ, hϖ⟩ := PadicAlgCl.isPrincipal_maximalIdeal_integers ℓ E.1
  rw [Ideal.submodule_span_eq] at hϖ
  have hmono : Mono (padicIntegersRegularEndOfAlgebra X ℓ E.1 ϖ).hom :=
    mono_padicIntegersRegularEnd_hom X ℓ E.1 ϖ hϖ
  let F := ProEtale.lowerStar Ab.{u + 1} f
  have : PreservesFiniteColimits F := preservesFiniteColimits_lowerStar_of_isFinite_ab f
  refine @isIso_pushHom_residueField_app_of_mono _ ℓ _ E.1 _ _ _ _ ϖ _ f hϖ _ ?_
    (fun q ↦ F.isZero_rightDerived_obj_of_exact _ q)
  erw [Mod.regularEndSMul_unit]
  exact (Mod.forget _).mono_of_mono_map hmono

private theorem map_condensedIntegerConstRingHom_fraction (x : O) :
    Γ.map aE (padicIntegersConstRingHom.{u} ℓ E x) =
      Profinite.continuousMapConstRingHom.{u} E.1 (x : E.1) :=
  Sheaf.Γ_map_ringHomΓSheafCompose _
    (Profinite.padicIntegersCondensedRingToPadicSubfieldCondensedRing ℓ E.1) _
    (fun _ _ ↦ rfl) _ (fun _ _ ↦ rfl) (fun _ ↦ rfl)

private theorem map_condensedIntegerConstRingHom_residue (x : O) :
    Γ.map aT (padicIntegersConstRingHom.{u} ℓ E x) =
      Profinite.continuousMapConstRingHom.{u} T (PadicAlgCl.integersResidue ℓ E.1 x) := by
  let := PadicAlgCl.normedFieldOfAlgebra ℓ E.1
  exact Sheaf.Γ_map_ringHomΓSheafCompose _
    (Profinite.continuousMapRingSheafMap (PadicAlgCl.integersResidue ℓ E.1)
      (PadicAlgCl.continuous_integersResidue ℓ E.1)) _
    (fun _ _ ↦ rfl) _ (fun _ _ ↦ rfl) (fun _ ↦ rfl)

variable (k : Type u) [Field k] [Fintype k]

local notation "X₁" => AffineSpace PUnit (Spec (CommRingCat.of k))
local notation "π" => AffineSpace.artinSchreierMap PUnit (Spec (CommRingCat.of k)) (Fintype.card k)

/-- The integral character as a character with values in condensed global sections. -/
def condensedIntegerCharacter (χ : AddChar k O) :
    AddChar k (Γ (Profinite.padicIntegersRingObj.{u} ℓ E.1)) :=
  (padicIntegersConstRingHom ℓ E).toMonoidHom.compAddChar χ

variable {k} {X : Scheme.{u}} [X.Over (Spec (.of k))]

private abbrev coeffFractionCharacter (χ : AddChar k O) : AddChar k E.1 :=
  (PadicAlgCl.integers ℓ E.1).subtype.toMonoidHom.compAddChar χ

local notation "χ₀" => condensedIntegerCharacter ℓ E k
local notation "AS₀" => condensedArtinSchreierSheafOf Λ₀ k X

set_option maxHeartbeats 1000000 in
/-- The degree-zero integral character sheaf rationalizes to the degree-zero
character sheaf of the induced `ℚ̄_ℓ`-character. -/
theorem nonempty_iso_ladicRationalization_artinSchreier
    [Invertible (Fintype.card k : Γ (Profinite.padicIntegersRingObj.{u} ℓ E.1))]
    (χ : AddChar k O) (b : Γ(X, ⊤)) :
    Nonempty ((ladicRationalization ℓ E X).obj
      ((DerivedCategory.singleFunctor _ 0).obj (AS₀ (χ₀ χ) b)) ≅
      (DerivedCategory.singleFunctor _ 0).obj
        (condensedArtinSchreierSheafOf (Profinite.padicAlgClRingObj ℓ) k X
          (condensedFourierCharacter k ℓ
            (E.1.subtype.toMonoidHom.compAddChar (coeffFractionCharacter ℓ E χ))) b)) := by
  let χE := coeffFractionCharacter ℓ E χ
  let ψE := (Profinite.continuousMapConstRingHom.{u} E.1).toMonoidHom.compAddChar χE
  have hc : (Γ.map aE).toMonoidHom.compAddChar (χ₀ χ) = ψE := by
    exact DFunLike.ext _ _ fun x ↦ map_condensedIntegerConstRingHom_fraction ℓ E (χ x)
  have : IsIso ((pushHom aE π).app (Mod.regular (condensedRingObj Λ₀ X₁))) :=
    isIso_pushHom_padicIntegersRingObjToContinuousMapRingObj ℓ E π _
  let e₀ := Langlands.ProEtale.condensedArtinSchreierSheafOfExtendScalarsIso k aE (χ₀ χ) b
  let e₁ := e₀ ≪≫ eqToIso (congrArg (fun ψ ↦ condensedArtinSchreierSheafOf ΛE k X ψ b) hc)
  have ha := leftDerivedExtendScalarsSingleFunctorIso ℓ E (AS₀ (χ₀ χ) b)
  obtain ⟨e₂⟩ := condensed_fourier_kernel_coefficient_comparison ℓ E k χE X b
  let F := Mod.extendScalars (coefficientMap (Profinite.padicSubfieldRingObjToPadicAlgCl ℓ E) X)
  have : PreservesFiniteLimits F :=
    preservesFiniteLimits_extendScalars_padicSubfieldRingObjToPadicAlgCl ℓ X E
  exact ⟨F.leftDerivedFunctor.mapIso (ha ≪≫ (DerivedCategory.singleFunctor _ 0).mapIso e₁) ≪≫
    F.singleFunctorCompLeftDerivedFunctorIso.app _ ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso e₂⟩

set_option maxHeartbeats 1000000 in
/-- Derived reduction of the degree-zero integral character sheaf gives the
degree-zero condensed character sheaf for the residue character. -/
theorem nonempty_iso_residue_artinSchreier
    [Invertible (Fintype.card k : Γ (Profinite.padicIntegersRingObj.{u} ℓ E.1))]
    (χ : AddChar k O) (b : Γ(X, ⊤)) :
    Nonempty (L(Mod.extendScalars (coefficientMap aT X)).obj
      ((DerivedCategory.singleFunctor _ 0).obj (AS₀ (χ₀ χ) b)) ≅
      (DerivedCategory.singleFunctor _ 0).obj
        (condensedArtinSchreierSheafOf ΛT k X
          ((Profinite.continuousMapConstRingHom.{u} T).toMonoidHom.compAddChar
            ((PadicAlgCl.integersResidue ℓ E.1).toMonoidHom.compAddChar χ)) b)) := by
  have hc : (Γ.map aT).toMonoidHom.compAddChar (χ₀ χ) =
      (Profinite.continuousMapConstRingHom.{u} T).toMonoidHom.compAddChar
        ((PadicAlgCl.integersResidue ℓ E.1).toMonoidHom.compAddChar χ) := by
    exact DFunLike.ext _ _ fun x ↦ map_condensedIntegerConstRingHom_residue ℓ E (χ x)
  have : Etale π := Etale.etale_artinSchreierMap
  have := isIso_pushHom_residue_regular ℓ E π
  let e₀ := Langlands.ProEtale.condensedArtinSchreierSheafOfExtendScalarsIso k aT (χ₀ χ) b
  let e₁ := e₀ ≪≫ eqToIso (congrArg (fun ψ ↦ condensedArtinSchreierSheafOf ΛT k X ψ b) hc)
  have hflat := (Langlands.ProEtale.isLocallyFree_condensedArtinSchreierSheafOf
    k (χ₀ χ) b).flat
  exact ⟨(Mod.extendScalars (coefficientMap aT X)).leftDerivedFunctorSingleFunctorIsoOfFlat
      hflat ≪≫ (DerivedCategory.singleFunctor _ 0).mapIso e₁⟩

end Langlands.Henniart.Laumon

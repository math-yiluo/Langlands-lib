import Langlands.BaseChange.Unitary.FrobeniusFactorCoordinates
import Langlands.BaseChange.Unitary.LangProduct

/-!
# Frobenius on the completed matrix factors
-/

set_option autoImplicit false

open Matrix Topology ValuativeRel
open Langlands.GroupTheory (LangSurjective)
open Langlands.LocalGalois.Separable.UnramifiedCompletion

namespace Langlands.BaseChange.Unitary

noncomputable section

variable {n : ℕ}

theorem langExchangeAut_sq {A : Type*} [Group A] (φ ι : MulAut A) (h : Commute φ ι) :
    langExchangeAut φ ι ^ 2 = MulEquiv.prodCongr φ φ := by
  have hc (x : A) : φ (ι x) = ι (φ x) := congrArg (fun e : MulAut A => e x) h.eq
  apply MulEquiv.ext
  intro x
  rw [pow_two]
  change (ι (ι.symm (φ x.1)), ι.symm (φ (ι x.2))) = (φ x.1, φ x.2)
  rw [hc, ι.apply_symm_apply, ι.symm_apply_apply]

theorem langExchangeAut_map {A I : Type*} [Group A] [Group I]
    (φ ι : MulAut A) (φI ιI : MulAut I) (f : I →* A)
    (hφ : ∀ x, φ (f x) = f (φI x)) (hι : ∀ x, ι (f x) = f (ιI x)) (x : I × I) :
    langExchangeAut φ ι (f x.1, f x.2) =
      (f (langExchangeAut φI ιI x).1, f (langExchangeAut φI ιI x).2) := by
  change (ι (f x.2), ι.symm (φ (f x.1))) = (f (ιI x.2), f (ιI.symm (φI x.1)))
  rw [hι, hφ]
  refine Prod.ext rfl ?_
  apply ι.injective
  rw [ι.apply_symm_apply, hι, ιI.apply_symm_apply]

namespace FrobeniusFieldEmbedding

variable {F B : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field B] [ValuativeRel B] [TopologicalSpace B]
  {m : ℕ} {c : B ≃+* B} (e : FrobeniusFieldEmbedding F B m c)

theorem isEmbedding_completedGLMap :
    letI := e.isDomain
    letI := e.isDVR
    letI := frobeniusCompletionTopology F
    IsEmbedding (GeneralLinearGroup.map (n := Fin n) e.fieldMap) := by
  let := e.isDomain
  let := e.isDVR
  let := frobeniusCompletionTopology F
  have he : IsEmbedding (RingHom.mapMatrix (m := Fin n) e.fieldMap).toMonoidHom := by
    change IsEmbedding (Pi.map fun _ : Fin n => Pi.map fun _ : Fin n =>
      (e.fieldMap : B → FractionRing (Integers F)))
    exact IsEmbedding.piMap fun _ => IsEmbedding.piMap fun _ => e.isEmbedding
  exact he.units_map

theorem arithmeticFrobenius_integerMap {x y : 𝒪[B]} (h : c (x : B) = (y : B)) :
    arithmeticFrobenius F (e.integerMap x) = e.integerMap y := by
  let := e.isDomain
  apply IsFractionRing.injective (Integers F) (FractionRing (Integers F))
  rw [← fractionArithmeticFrobenius_algebraMap, ← e.map_integer, e.map_frobenius, h,
    e.map_integer]

theorem completedHermitianTwist_fieldMap (J : GL (Fin n) (𝒪[B])) (g : GL (Fin n) B) :
    completedHermitianTwist F (GeneralLinearGroup.map e.integerMap J)
      (GeneralLinearGroup.map e.fieldMap g) =
    GeneralLinearGroup.map e.fieldMap
      ((MulAut.conj (GeneralLinearGroup.map (𝒪[B]).subtype J) * inverseTransposeAut *
        generalLinearCoeffAut c : MulAut (GL (Fin n) B)) g) := by
  rw [completedHermitianTwist, MulAut.mul_apply, e.completedGLFrobenius_fieldMap,
    e.completedGLIntegralMap_integerMap, MulAut.mul_apply]
  exact (generalLinear_map_conjInverseTranspose e.fieldMap
    (GeneralLinearGroup.map (𝒪[B]).subtype J) (generalLinearCoeffAut c g)).symm

end FrobeniusFieldEmbedding

section Exchange

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Inverse transposition followed by conjugation by the integral form. -/
abbrev integralFormTwist (J : GL (Fin n) (Integers F)) : MulAut (GL (Fin n) (Integers F)) :=
  MulAut.conj J * inverseTransposeAut

/-- The form automorphism on the completed general linear group. -/
abbrev completedFormTwist (J : GL (Fin n) (Integers F)) : MulAut (CompletedGL F n) :=
  MulAut.conj (completedGLIntegralMap F n J) * inverseTransposeAut

theorem completedFormTwist_integralMap (J g : GL (Fin n) (Integers F)) :
    completedFormTwist F J (completedGLIntegralMap F n g) =
      completedGLIntegralMap F n (integralFormTwist F J g) :=
  (generalLinear_map_conjInverseTranspose _ _ _).symm

theorem completedFormTwist_commute (J : GL (Fin n) (Integers F))
    (hJ : generalLinearArithmeticFrobenius F n J = J) :
    Commute (completedGLFrobenius F n) (completedFormTwist F J) :=
  generalLinearCoeffAut_commute_conjInverseTranspose _ _
    ((completedGLFrobenius_integralMap F J).trans (congrArg (completedGLIntegralMap F n) hJ))

/-- Frobenius interchanges the two completed matrix factors of a paired orbit. -/
abbrev completedExchangeTwist (J : GL (Fin n) (Integers F)) :
    MulAut (CompletedGL F n × CompletedGL F n) :=
  langExchangeAut (completedGLFrobenius F n) (completedFormTwist F J)

/-- The exchange automorphism on the integral model. -/
abbrev integralExchangeTwist (J : GL (Fin n) (Integers F)) :
    MulAut (GL (Fin n) (Integers F) × GL (Fin n) (Integers F)) :=
  langExchangeAut (generalLinearArithmeticFrobenius F n) (integralFormTwist F J)

theorem langSurjective_integralExchangeTwist (J : GL (Fin n) (Integers F))
    (hJ : generalLinearArithmeticFrobenius F n J = J) :
    LangSurjective (integralExchangeTwist F J) ∧
      LangSurjective (integralExchangeTwist F J ^ 2 : MulAut _) :=
  (langSurjective_exchange (generalLinearArithmeticFrobenius F n) (integralFormTwist F J)
    (generalLinearCoeffAut_commute_conjInverseTranspose _ _ hJ)
    (by simpa only [pow_one] using langSurjective_generalLinear F n 1 (by decide))).2

theorem completedExchangeTwist_integralMap (J : GL (Fin n) (Integers F))
    (x : GL (Fin n) (Integers F) × GL (Fin n) (Integers F)) :
    completedExchangeTwist F J (completedGLIntegralMap F n x.1, completedGLIntegralMap F n x.2) =
      (completedGLIntegralMap F n (integralExchangeTwist F J x).1,
        completedGLIntegralMap F n (integralExchangeTwist F J x).2) :=
  langExchangeAut_map _ _ _ _ (completedGLIntegralMap F n)
    (completedGLFrobenius_integralMap F) (completedFormTwist_integralMap F J) x

theorem completedExchangeTwist_sq (J : GL (Fin n) (Integers F))
    (hJ : generalLinearArithmeticFrobenius F n J = J) :
    completedExchangeTwist F J ^ 2 =
      MulEquiv.prodCongr (completedGLFrobenius F n) (completedGLFrobenius F n) :=
  langExchangeAut_sq _ _ (completedFormTwist_commute F J hJ)

variable [IsDomain (Integers F)] [IsDiscreteValuationRing (Integers F)]

local instance : TopologicalSpace (FractionRing (Integers F)) := frobeniusCompletionTopology F
local instance : ValuativeRel (FractionRing (Integers F)) := frobeniusCompletionValuativeRel F
local instance : IsValuativeTopology (FractionRing (Integers F)) :=
  frobeniusCompletion_isValuativeTopology F

theorem continuous_completedExchangeTwist (J : GL (Fin n) (Integers F)) :
    Continuous (completedExchangeTwist F J) := by
  change Continuous (fun x : CompletedGL F n × CompletedGL F n =>
    (completedFormTwist F J x.2, (completedFormTwist F J).symm (completedGLFrobenius F n x.1)))
  have h : Continuous (completedFormTwist F J) := by
    change Continuous (fun x => completedGLIntegralMap F n J * inverseTransposeAut x *
      (completedGLIntegralMap F n J)⁻¹)
    exact (continuous_const.mul continuous_inverseTransposeAut).mul continuous_const
  have h' : Continuous (completedFormTwist F J).symm := by
    change Continuous (fun x => inverseTransposeAut
      ((completedGLIntegralMap F n J)⁻¹ * x * completedGLIntegralMap F n J))
    exact continuous_inverseTransposeAut.comp ((continuous_const.mul continuous_id).mul
      continuous_const)
  exact (h.comp continuous_snd).prodMk
    (h'.comp ((continuous_completedGLFrobenius F).comp continuous_fst))

end Exchange

namespace FrobeniusFieldEmbedding

variable {B : Type*} [Field B] [ValuativeRel B] [TopologicalSpace B] [IsNonarchimedeanLocalField B]
  (e : FrobeniusFieldEmbedding B B 1 (RingEquiv.refl B))

theorem completedExchangeTwist_fieldMap (J : GL (Fin n) (𝒪[B]))
    (x : GL (Fin n) B × GL (Fin n) B) :
    let i := GeneralLinearGroup.map e.fieldMap
    let ι := MulAut.conj (GeneralLinearGroup.map (𝒪[B]).subtype J) * inverseTransposeAut
    completedExchangeTwist B (GeneralLinearGroup.map e.integerMap J) (i x.1, i x.2) =
      (i (langExchangeAut 1 ι x).1, i (langExchangeAut 1 ι x).2) := by
  dsimp only
  apply langExchangeAut_map
  · intro g
    exact e.completedGLFrobenius_fieldMap g
  · intro g
    rw [completedFormTwist, e.completedGLIntegralMap_integerMap]
    exact (generalLinear_map_conjInverseTranspose _ _ _).symm

end FrobeniusFieldEmbedding

end

end Langlands.BaseChange.Unitary

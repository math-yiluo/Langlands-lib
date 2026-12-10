import Langlands.BaseChange.Unitary.FrobeniusCompletionMatrix
import Langlands.BaseChange.Unitary.KottwitzFixedCosetsStatement

/-! The Hermitian and exchanged-factor automorphisms of the completed groups. -/

noncomputable section

set_option autoImplicit false

open Matrix Topology ValuativeRel
open Langlands.GroupTheory (LangSurjective)
open Langlands.UnitaryDiscriminant
open Langlands.LocalGalois.Separable.UnramifiedCompletion

namespace Langlands.BaseChange.Unitary

/-- Lang surjectivity descends along a surjective intertwining homomorphism. -/
theorem langSurjective_of_intertwining {I A : Type*} [Group I] [Group A]
    {σI : I → I} {σ : A → A} (i : I →* A) (hi : Function.Surjective i)
    (h : ∀ x, σ (i x) = i (σI x)) (hLang : LangSurjective σI) : LangSurjective σ := by
  intro a
  obtain ⟨a', rfl⟩ := hi a
  obtain ⟨b, hb⟩ := hLang a'
  exact ⟨i b, by rw [h, ← map_inv, ← map_mul, hb]⟩

/-- An integral model with intertwining Frobenius defines a level of degree two. -/
def KottwitzLevel.ofIntegralGroup {A I : Type*} [Group A] [Group I]
    (σ : MulAut A) (σI : MulAut I) (i : I →* A) (h : ∀ x, σ (i x) = i (σI x))
    (hlang : LangSurjective σI) (hlang₂ : LangSurjective (σI ^ 2 : MulAut I)) :
    KottwitzLevel A := by
  have hs : ∀ x, σ x ∈ i.range ↔ x ∈ i.range := fun x => by
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨σI.symm y, σ.injective (by rw [h, σI.apply_symm_apply, hy])⟩
    · rintro ⟨y, rfl⟩
      exact ⟨σI y, (h y).symm⟩
  refine ⟨σ, 2, by decide, i.range, hs, ?_, ?_⟩
  · apply langSurjective_of_intertwining i.rangeRestrict i.rangeRestrict_surjective ?_ hlang
    exact fun x => Subtype.ext (h x)
  · apply langSurjective_of_intertwining i.rangeRestrict i.rangeRestrict_surjective ?_ hlang₂
    intro x
    apply Subtype.ext
    change (σ ^ 2) (i x) = i ((σI ^ 2) x)
    rw [pow_two, pow_two, MulAut.mul_apply, MulAut.mul_apply, h, h]

variable {n : ℕ}

theorem generalLinearCoeffAut_commute_inverseTranspose {R : Type*} [CommRing R]
    (φ : RingAut R) :
    Commute (generalLinearCoeffAut φ : MulAut (GL (Fin n) R)) inverseTransposeAut :=
  MulEquiv.ext fun g => (invTranspose_map φ.toRingHom g).symm

theorem generalLinearCoeffAut_commute_conjInverseTranspose {R : Type*} [CommRing R]
    (φ : RingAut R) (J : GL (Fin n) R) (hJ : generalLinearCoeffAut φ J = J) :
    Commute (generalLinearCoeffAut φ) (MulAut.conj J * inverseTransposeAut) := by
  have h (g : GL (Fin n) R) :
      generalLinearCoeffAut φ (inverseTransposeAut g) =
        inverseTransposeAut (generalLinearCoeffAut φ g) :=
    (invTranspose_map φ.toRingHom g).symm
  apply MulEquiv.ext
  intro g
  change generalLinearCoeffAut φ (J * inverseTransposeAut g * J⁻¹) =
    J * inverseTransposeAut (generalLinearCoeffAut φ g) * J⁻¹
  rw [map_mul, map_mul, map_inv, hJ, h]

/-- Hermitian Frobenius squares to coefficient Frobenius squared. -/
theorem conjInverseTransposeFrobenius_sq {R : Type*} [CommRing R]
    (φ : RingAut R) (J : GL (Fin n) R)
    (hJ : (generalLinearCoeffAut φ J).val.transpose = J.val) :
    (MulAut.conj J * inverseTransposeAut * generalLinearCoeffAut φ) ^ 2 =
      (generalLinearCoeffAut (I := Fin n) φ) ^ 2 := by
  let S := generalLinearCoeffAut (I := Fin n) φ
  let D : MulAut (GL (Fin n) R) := inverseTransposeAut
  let T := D * S
  have hcomm (g : GL (Fin n) R) : S (D g) = D (S g) := (invTranspose_map φ.toRingHom g).symm
  have hT (g : GL (Fin n) R) : T (T g) = S (S g) := by
    change D (S (D (S g))) = _
    rw [hcomm]
    exact invTranspose_invTranspose _
  have hTJ : T J = J⁻¹ := by
    apply inv_injective
    rw [inv_inv]
    exact Units.ext hJ
  rw [pow_two, pow_two]
  apply MulEquiv.ext
  intro g
  change J * T (J * T g * J⁻¹) * J⁻¹ = S (S g)
  rw [map_mul, map_mul, map_inv, hTJ, inv_inv, hT]
  simp [mul_assoc]

theorem continuous_inverseTransposeAut {R : Type*} [CommRing R] [TopologicalSpace R] :
    Continuous (inverseTransposeAut : MulAut (GL (Fin n) R)) :=
  Units.continuous_iff.mpr ⟨Units.continuous_coe_inv.matrix_transpose,
    Units.continuous_val.matrix_transpose⟩

theorem generalLinear_map_conjInverseTranspose {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (J g : GL (Fin n) R) :
    GeneralLinearGroup.map f
        ((MulAut.conj J * inverseTransposeAut : MulAut (GL (Fin n) R)) g) =
      (MulAut.conj (GeneralLinearGroup.map f J) * inverseTransposeAut :
        MulAut (GL (Fin n) S))
        (GeneralLinearGroup.map f g) := by
  change GeneralLinearGroup.map f (J * invTranspose g * J⁻¹) =
    GeneralLinearGroup.map f J * invTranspose (GeneralLinearGroup.map f g) *
      (GeneralLinearGroup.map f J)⁻¹
  rw [map_mul, map_mul, map_inv, invTranspose_map]

theorem conjInverseTranspose_inv {R : Type*} [CommRing R] (J J' : GL (Fin n) R)
    (hJ : J'.val.transpose = J.val) :
    (MulAut.conj J * inverseTransposeAut).symm = MulAut.conj J' * inverseTransposeAut := by
  let D : MulAut (GL (Fin n) R) := inverseTransposeAut
  have hDJ : D J' = J⁻¹ := by
    apply inv_injective
    rw [inv_inv]
    exact Units.ext hJ
  apply MulEquiv.ext
  intro g
  apply (MulAut.conj J * inverseTransposeAut).injective
  rw [MulEquiv.apply_symm_apply]
  change g = J * D (J' * D g * J'⁻¹) * J⁻¹
  rw [map_mul, map_mul, map_inv, hDJ, inv_inv,
    show D (D g) = g from invTranspose_invTranspose g]
  group

section Completion

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The Hermitian Frobenius over the completed fraction field. -/
def completedHermitianTwist (J : GL (Fin n) (Integers F)) : MulAut (CompletedGL F n) :=
  MulAut.conj (completedGLIntegralMap F n J) * inverseTransposeAut * completedGLFrobenius F n

theorem completedHermitianTwist_integralMap (J g : GL (Fin n) (Integers F)) :
    completedHermitianTwist F J (completedGLIntegralMap F n g) =
      completedGLIntegralMap F n (hermitianTwist F n J g) := by
  rw [completedHermitianTwist, MulAut.mul_apply, completedGLFrobenius_integralMap]
  exact (generalLinear_map_conjInverseTranspose _ J _).symm

theorem completedHermitianTwist_sq (J : GL (Fin n) (Integers F))
    (hJ : (generalLinearArithmeticFrobenius F n J).val.transpose = J.val) :
    completedHermitianTwist F J ^ 2 = completedGLFrobenius F n ^ 2 := by
  apply conjInverseTransposeFrobenius_sq
  rw [show generalLinearCoeffAut (fractionArithmeticFrobenius F)
    (completedGLIntegralMap F n J) = completedGLIntegralMap F n
    (generalLinearArithmeticFrobenius F n J) from completedGLFrobenius_integralMap F J]
  ext i j
  exact congrArg (fun x : Matrix (Fin n) (Fin n) (Integers F) =>
    algebraMap (Integers F) _ (x i j)) hJ

variable [IsDomain (Integers F)] [IsDiscreteValuationRing (Integers F)]

local instance : TopologicalSpace (FractionRing (Integers F)) := frobeniusCompletionTopology F
local instance : ValuativeRel (FractionRing (Integers F)) := frobeniusCompletionValuativeRel F
local instance : IsValuativeTopology (FractionRing (Integers F)) :=
  frobeniusCompletion_isValuativeTopology F

theorem continuous_completedHermitianTwist (J : GL (Fin n) (Integers F)) :
    Continuous (completedHermitianTwist F J) := by
  change Continuous (fun g => completedGLIntegralMap F n J *
    inverseTransposeAut (completedGLFrobenius F n g) * (completedGLIntegralMap F n J)⁻¹)
  exact (continuous_const.mul
    (continuous_inverseTransposeAut.comp (continuous_completedGLFrobenius F))).mul continuous_const

end Completion

end Langlands.BaseChange.Unitary

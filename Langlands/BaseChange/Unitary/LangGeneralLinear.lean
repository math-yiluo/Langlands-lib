import Langlands.BaseChange.Unitary.LangGeneralLinearStatement
import Langlands.BaseChange.Unitary.LangMatrixLift
import Mathlib.Algebra.Ring.Aut
import Mathlib.FieldTheory.Finite.GaloisField

/-! # Integral Lang surjectivity for the general linear group -/

noncomputable section

universe u

open IsLocalRing Matrix ValuativeRel Langlands.GroupTheory Langlands.UnitaryDiscriminant
open Langlands.LocalGalois.Separable Langlands.LocalGalois.Separable.UnramifiedCompletion

namespace Langlands.BaseChange.Unitary

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "φ" => AlgEquiv.toRingEquiv (arithmeticFrobenius F)

/-- The completed unramified integers are complete for their maximal ideal. -/
theorem integers_isAdicComplete :
    IsAdicComplete (maximalIdeal (Integers F)) (Integers F) := by
  let : IsDiscreteValuationRing (fixedFieldIntegers F) :=
    fixedFieldIntegersIsDVR_of_valuesFromBase F (fixedFieldValuesFromBase F)
  change IsAdicComplete (maximalIdeal
    (AdicCompletion (maximalIdeal (fixedFieldIntegers F)) (fixedFieldIntegers F))) _
  infer_instance

/-- The residue action of a power of arithmetic Frobenius. -/
theorem residue_arithmeticFrobenius_pow (m : ℕ) (x : Integers F) :
    residue (Integers F) ((φ ^ m) x) =
      residue (Integers F) x ^ (Nat.card 𝓀[F] ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', RingAut.mul_apply]
    change residue (Integers F) (arithmeticFrobenius F ((φ ^ m) x)) = _
    rw [residue_arithmeticFrobenius, ih, ← pow_mul, pow_succ]

/-- Every power of arithmetic Frobenius fixes the image of the ground integer ring. -/
theorem arithmeticFrobenius_pow_algebraMap (m : ℕ) (x : 𝒪[F]) :
    (φ ^ m) (algebraMap 𝒪[F] (Integers F) x) = algebraMap 𝒪[F] (Integers F) x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', RingAut.mul_apply, ih]
    exact (arithmeticFrobenius F).commutes x

private def generalLinearCoeffAutHom (I R : Type*) [Fintype I] [DecidableEq I] [CommRing R] :
    RingAut R →* MulAut (GL I R) where
  toFun := generalLinearCoeffAut
  map_one' := by ext g i j; rfl
  map_mul' f g := by ext a i j; rfl

/-- A power of matrix arithmetic Frobenius acts entrywise by the same ring power. -/
theorem generalLinearArithmeticFrobenius_pow_apply (n m : ℕ) (g : GL (Fin n) (Integers F)) :
    (generalLinearArithmeticFrobenius F n ^ m) g =
      GeneralLinearGroup.map (φ ^ m).toRingHom g := by
  change (generalLinearCoeffAutHom (Fin n) (Integers F) φ ^ m) g = _
  rw [← map_pow]
  rfl

/-- Split Frobenius and inverse-transpose Frobenius both have surjective Lang maps
for every positive power of the coefficient Frobenius. -/
theorem langSurjective_arithmeticFrobenius_matrix (n m : ℕ) (hm : 0 < m) :
    LangSurjective (GeneralLinearGroup.map (φ ^ m).toRingHom :
      GL (Fin n) (Integers F) →* GL (Fin n) (Integers F)) ∧
    LangSurjective (invTranspose.comp (GeneralLinearGroup.map (φ ^ m).toRingHom) :
      GL (Fin n) (Integers F) →* GL (Fin n) (Integers F)) := by
  let := integers_isAdicComplete F
  let : IsAlgClosed (Residue F) := IsAlgClosure.isAlgClosed 𝓀[F]
  let p := ringChar 𝓀[F]
  let : Fact p.Prime := ⟨CharP.prime_ringChar 𝓀[F]⟩
  let : Algebra (ZMod p) 𝓀[F] := ZMod.algebra _ _
  let : ExpChar (Residue F) p :=
    expChar_of_injective_algebraMap (algebraMap 𝓀[F] (Residue F)).injective p
  let e := Module.finrank (ZMod p) 𝓀[F] * m
  have hcard : p ^ e = Nat.card 𝓀[F] ^ m := by
    rw [pow_mul, FiniteField.pow_finrank_eq_natCard]
  have he : 2 ≤ p ^ e := by
    rw [hcard]
    exact one_lt_pow' Finite.one_lt_card hm.ne'
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  have hres : (residue (Integers F)).comp (φ ^ m).toRingHom =
      (langPowerMap (Residue F) p e (Residue F)).comp (residue (Integers F)) := by
    ext x
    change residue (Integers F) ((φ ^ m) x) = residue (Integers F) x ^ p ^ e
    rw [residue_arithmeticFrobenius_pow, hcard]
  exact ⟨langSurjective_lift_gl p e he (maximalIdeal_eq_span_uniformizer F hπ)
      _ (arithmeticFrobenius_pow_algebraMap F m π) hres,
    langSurjective_lift_invTranspose_gl p e he (maximalIdeal_eq_span_uniformizer F hπ)
      _ (arithmeticFrobenius_pow_algebraMap F m π) hres⟩

/-- Integral Lang surjectivity for positive powers of arithmetic Frobenius on `GL_n`. -/
theorem langSurjective_generalLinear : LangSurjectiveGeneralLinearStatement := by
  intro F _ _ _ _ n m hm a
  obtain ⟨k, hk⟩ := (langSurjective_arithmeticFrobenius_matrix F n m hm).1 a
  exact ⟨k, (generalLinearArithmeticFrobenius_pow_apply F n m k).symm ▸ hk⟩

end Langlands.BaseChange.Unitary

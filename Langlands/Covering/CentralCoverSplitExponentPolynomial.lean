import Langlands.Global.IntertwiningDifference.Roots
import Langlands.Covering.CentralCoverSplitExponentDecomposition
import Langlands.Global.AdelicExponentPolynomials

/-! Polynomial equations for translation by a lifted positive split element. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Multiplicative Polynomial
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints

universe u v

variable {F : Type u} [Field F] {P : GroupScheme (Spec (CommRingCat.of F))}
  {E : Type v} [Group E] (s : Multiplicative (RealCharacterDual F P) →* E)

local notation "D" => RealCharacterDual F P

private theorem orbit_splitDifference (lam : ComplexCharacterParameter F P) (a : D)
    (f : E → ℂ) (e : E) :
    let c := Complex.exp (complexParameterPairing F P lam a)
    let p : D → ℂ := fun ℓ => f (s (ofAdd ℓ) * e) *
      Complex.exp (-complexParameterPairing F P lam ℓ)
    (fun ℓ : D => (leftTranslationEnd (s (ofAdd a)) - algebraMap ℂ _ c) f (s (ofAdd ℓ) * e) *
      Complex.exp (-complexParameterPairing F P lam ℓ)) = c • polynomialDifference a p := by
  dsimp only
  funext ℓ
  have hshift : s (ofAdd a) * (s (ofAdd ℓ) * e) = s (ofAdd (ℓ + a)) * e := by
    rw [← mul_assoc, ← map_mul, ← ofAdd_add, add_comm a ℓ]
  have he : Complex.exp (complexParameterPairing F P lam a) *
      Complex.exp (-complexParameterPairing F P lam (ℓ + a)) =
      Complex.exp (-complexParameterPairing F P lam ℓ) := by
    rw [← Complex.exp_add, map_add]
    congr 1
    abel
  simp only [LinearMap.sub_apply, leftTranslationEnd, LinearMap.funLeft_apply,
    Module.algebraMap_end_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, polynomialDifference_apply,
    hshift, sub_mul]
  rw [← he]
  ring

/-- A lifted split translate obeys the polynomial equation with root given by the
unnormalized exponent and multiplicity one more than the degree bound. -/
def CoverSplitExponentPolynomialStatement (lam : ComplexCharacterParameter F P) (k : ℕ)
    (f : E → ℂ) : Prop :=
  HasCoverSplitExponentOfDegree s lam k f → ∀ a : D,
    aeval (leftTranslationEnd (s (ofAdd a)))
      ((X - C (Complex.exp (complexParameterPairing F P lam a))) ^ (k + 1)) f = 0

theorem coverSplitExponentPolynomial (lam : ComplexCharacterParameter F P) (k : ℕ)
    (f : E → ℂ) : CoverSplitExponentPolynomialStatement s lam k f := by
  intro hf a
  let c := Complex.exp (complexParameterPairing F P lam a)
  let T := leftTranslationEnd (s (ofAdd a)) - algebraMap ℂ _ c
  change aeval (leftTranslationEnd (s (ofAdd a))) ((X - C c) ^ (k + 1)) f = 0
  rw [map_pow, map_sub, aeval_X, aeval_C]
  change (T ^ (k + 1)) f = 0
  induction k generalizing f with
  | zero =>
    rw [Nat.zero_add, pow_one]
    funext e
    have h := congrFun (orbit_splitDifference s lam a f e) 0
    change T f (s (ofAdd 0) * e) * Complex.exp (-complexParameterPairing F P lam 0) = _ at h
    rw [polynomialDifference_eq_zero_of_mem_degree_zero a (hf e)] at h
    simpa [ofAdd_zero] using h
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply]
    apply ih
    intro e
    rw [orbit_splitDifference s lam a f e]
    exact (polynomialFunctions D k).smul_mem _ (polynomialDifference_mem a (hf e))

end Langlands.Covering.CentralCover

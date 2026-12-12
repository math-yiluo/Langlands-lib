import Langlands.Analysis.BilinFormExponentialLaplacian
import Langlands.LinearAlgebra.WeylDenominatorIdentity

noncomputable section

open Function

namespace Langlands.LinearAlgebra.WeylCharacter

open Langlands.Analysis Langlands.LinearAlgebra.DominantTriangular

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {M N ι : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}

private def exponentialCharacter (χ : Multiplicative M →* ℂ) (ℓ : M →+ (V →L[ℝ] ℂ))
    (x : V) : Multiplicative M →* ℂ where
  toFun μ := χ μ * Complex.exp (ℓ μ.toAdd x)
  map_one' := by
    change χ 1 * Complex.exp (ℓ 0 x) = 1
    simp
  map_mul' μ ν := by
    change χ (μ * ν) * Complex.exp (ℓ (μ.toAdd + ν.toAdd) x) =
      χ μ * Complex.exp (ℓ μ.toAdd x) * (χ ν * Complex.exp (ℓ ν.toAdd x))
    simp only [map_mul, map_add, add_apply, Complex.exp_add]
    ring

variable (b : P.Base) [Fintype ι]

/-- Evaluate the Weyl denominator at the product of a fixed character and
    exponential characters associated to linear covectors. -/
def exponentialWeylDenominator (ρ : M) (χ : Multiplicative M →* ℂ)
    (ℓ : M →+ (V →L[ℝ] ℂ)) (x : V) : ℂ :=
  AddMonoidAlgebra.lift ℤ ℂ M (exponentialCharacter χ ℓ x) (denominator b ρ)

/-- The evaluated denominator is the product over positive roots. -/
theorem exponentialWeylDenominator_apply (ρ : M) (χ : Multiplicative M →* ℂ)
    (ℓ : M →+ (V →L[ℝ] ℂ)) (x : V) :
    exponentialWeylDenominator b ρ χ ℓ x =
      (χ (Multiplicative.ofAdd ρ) * Complex.exp (ℓ ρ x)) *
        ∏ i ∈ posRoots b, (1 - χ (Multiplicative.ofAdd (-P.root i)) *
          Complex.exp (-ℓ (P.root i) x)) := by
  simp [exponentialWeylDenominator, denominator, AddMonoidAlgebra.lift_single,
    exponentialCharacter, neg_apply]

/-- The square of the evaluated denominator is the product over both signs
    of the roots, up to the sign of the number of positive roots. -/
theorem exponentialWeylDenominator_sq {ρ : M}
    (hρ : 2 • ρ = ∑ i ∈ posRoots b, P.root i)
    (χ : Multiplicative M →* ℂ) (ℓ : M →+ (V →L[ℝ] ℂ)) (x : V) :
    exponentialWeylDenominator b ρ χ ℓ x ^ 2 =
      (-1 : ℂ) ^ (posRoots b).card * ∏ i ∈ posRoots b,
        ((1 - χ (Multiplicative.ofAdd (P.root i)) * Complex.exp (ℓ (P.root i) x)) *
          (1 - χ (Multiplicative.ofAdd (-P.root i)) * Complex.exp (ℓ (-P.root i) x))) := by
  classical
  let φ := exponentialCharacter χ ℓ x
  let v (i : ι) := φ (Multiplicative.ofAdd (P.root i))
  let w (i : ι) := φ (Multiplicative.ofAdd (-P.root i))
  have hD : exponentialWeylDenominator b ρ χ ℓ x =
      φ (Multiplicative.ofAdd ρ) * ∏ i ∈ posRoots b, (1 - w i) := by
    rw [exponentialWeylDenominator_apply]
    simp [φ, w, exponentialCharacter, neg_apply]
  have hsum (s : Finset ι) : φ (Multiplicative.ofAdd (∑ i ∈ s, P.root i)) = ∏ i ∈ s, v i := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi, ← ih]
      exact map_mul φ _ _
  have hφ : φ (Multiplicative.ofAdd ρ) ^ 2 = ∏ i ∈ posRoots b, v i := by
    rw [pow_two, ← map_mul]
    change φ (Multiplicative.ofAdd (ρ + ρ)) = _
    rw [← two_nsmul, hρ, hsum]
  have hvw (i : ι) : v i * w i = 1 := by
    dsimp only [v, w]
    rw [← map_mul]
    change φ (Multiplicative.ofAdd (P.root i + -P.root i)) = 1
    rw [add_neg_cancel]
    exact map_one φ
  change _ = (-1 : ℂ) ^ (posRoots b).card *
    ∏ i ∈ posRoots b, ((1 - v i) * (1 - w i))
  rw [hD, mul_pow, hφ, ← Finset.prod_pow, ← Finset.prod_mul_distrib,
    ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  calc
    v i * (1 - w i) ^ 2 = (v i - v i * w i) * (1 - w i) := by ring
    _ = (v i - 1) * (1 - w i) := by rw [hvw]
    _ = (-1) * ((1 - v i) * (1 - w i)) := by ring

variable [P.IsReduced] [Module.Free ℤ M] [Module.Finite ℤ M]

/-- The exponential denominator is a finite sum of exponentials indexed
    by the Weyl orbit of the shift. -/
theorem exponentialWeylDenominator_eq_alternant [Fintype (reflectionGroup P)] {ρ : M}
    (hρ : ∀ a : b.support, P.toLinearMap ρ (P.coroot a) = 1)
    (χ : Multiplicative M →* ℂ) (ℓ : M →+ (V →L[ℝ] ℂ)) (x : V) :
    exponentialWeylDenominator b ρ χ ℓ x =
      ∑ w : reflectionGroup P,
        (((LinearMap.det (w : M ≃ₗ[ℤ] M).toLinearMap : ℤ) : ℂ) *
          χ (Multiplicative.ofAdd ((w : M ≃ₗ[ℤ] M) ρ))) *
          Complex.exp (ℓ ((w : M ≃ₗ[ℤ] M) ρ) x) := by
  rw [exponentialWeylDenominator, denominator_eq_alternant_of_pairing_eq_one b hρ, alternant_eq_sum,
    map_sum]
  simp only [AddMonoidAlgebra.lift_single, exponentialCharacter, MonoidHom.coe_mk, OneHom.coe_mk,
    Algebra.smul_def, algebraMap_int_eq, mul_assoc]
  rfl

/-- An evaluated Weyl denominator is a quadratic eigenfunction whenever
    the Weyl translates of the shift have a common inverse quadratic value. -/
theorem bilinFormLaplacian_exponentialWeylDenominator
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : LinearMap.BilinForm ℝ V) (hB : B.Nondegenerate) (c : Module.Basis κ ℝ V)
    {ρ : M} (hρ : ∀ a : b.support, P.toLinearMap ρ (P.coroot a) = 1)
    (χ : Multiplicative M →* ℂ) (ℓ : M →+ (V →L[ℝ] ℂ))
    (hℓ : ∀ w : reflectionGroup P, complexCovectorQuadratic B hB c (ℓ ((w : M ≃ₗ[ℤ] M) ρ)) =
      complexCovectorQuadratic B hB c (ℓ ρ)) (x : V) :
    bilinFormLaplacian B hB c (exponentialWeylDenominator b ρ χ ℓ) x =
      complexCovectorQuadratic B hB c (ℓ ρ) * exponentialWeylDenominator b ρ χ ℓ x := by
  classical
  let : Fintype (reflectionGroup P) := Fintype.ofFinite _
  let A (w : reflectionGroup P) := ((LinearMap.det (w : M ≃ₗ[ℤ] M).toLinearMap : ℤ) : ℂ) *
    χ (Multiplicative.ofAdd ((w : M ≃ₗ[ℤ] M) ρ))
  let L (w : reflectionGroup P) := ℓ ((w : M ≃ₗ[ℤ] M) ρ)
  have hfun : exponentialWeylDenominator b ρ χ ℓ = fun y =>
      ∑ w : reflectionGroup P, A w * Complex.exp (L w y) :=
    funext (exponentialWeylDenominator_eq_alternant b hρ χ ℓ)
  rw [hfun]
  exact bilinFormLaplacian_sum_exp_linear B hB c Finset.univ A L
    (complexCovectorQuadratic B hB c (ℓ ρ)) (fun w _ => hℓ w) x

end Langlands.LinearAlgebra.WeylCharacter

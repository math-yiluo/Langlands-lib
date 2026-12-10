import Langlands.Analysis.CoordinateGermMonomialPairing
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Differential pairing of block Vandermonde polynomials

Each term of the determinant expansion assigns a permutation of the exponents
`0, …, r - 1` to its block of size `r`. The monomial pairing is diagonal in
these exponent assignments.
-/

open MvPolynomial
open scoped BigOperators Classical Nat

namespace Langlands.Analysis

noncomputable section

set_option autoImplicit false

variable {ι σ : Type*} [Fintype ι] (r : ι → ℕ)
local notation "Blocks" => (Σ i : ι, Fin (r i))
private abbrev BlockPermutations := ∀ i : ι, Equiv.Perm (Fin (r i))
local notation "Permutations" => BlockPermutations r
local notation "Polynomials" => MvPolynomial σ ℂ

/-- The product of ordered coordinate differences within each block. -/
def coordinateBlockVandermonde (e : Blocks ≃ σ) : Polynomials :=
  ∏ i : ι, ∏ a : Fin (r i), ∏ b : Fin (r i),
    if a < b then X (e ⟨i, a⟩) - X (e ⟨i, b⟩) else 1

private def permutationCoordinates (e : Blocks ≃ σ) (w : Permutations) : Blocks ≃ σ :=
  (Equiv.sigmaCongrRight w).trans e

private def permutationExponents (e : Blocks ≃ σ) (w : Permutations) : σ →₀ ℕ :=
  ∑ i : ι, ∑ j : Fin (r i), Finsupp.single (e ⟨i, w i j⟩) j.val

private theorem permutationExponents_permutationCoordinates
    (e : Blocks ≃ σ) (w : Permutations) (a : Blocks) :
    permutationExponents r e w (permutationCoordinates r e w a) = a.2.val := by
  have h : permutationExponents r e w =
      ∑ b : Blocks, Finsupp.single (permutationCoordinates r e w b) b.2.val := by
    rw [Fintype.sum_sigma]
    rfl
  rw [h]
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply]

private theorem permutationExponents_apply
    (e : Blocks ≃ σ) (w : Permutations) (i : ι) (j : Fin (r i)) :
    permutationExponents r e w (e ⟨i, j⟩) = ((w i).symm j).val := by
  simpa [permutationCoordinates] using
    permutationExponents_permutationCoordinates r e w ⟨i, (w i).symm j⟩

private theorem permutationExponents_injective (e : Blocks ≃ σ) :
    Function.Injective (permutationExponents r e) := by
  intro w v h
  funext i
  apply Equiv.symm_bijective.injective
  ext j
  have he := DFunLike.congr_fun h (e ⟨i, j⟩)
  simpa only [permutationExponents_apply] using he

private theorem permutationExponents_factorials [Fintype σ]
    (e : Blocks ≃ σ) (w : Permutations) :
    ∏ j : σ, ((permutationExponents r e w j)! : ℂ) =
      ∏ i : ι, ∏ j : Fin (r i), (j.val ! : ℂ) := by
  rw [← (permutationCoordinates r e w).prod_comp
    (fun j => ((permutationExponents r e w j)! : ℂ))]
  simp only [permutationExponents_permutationCoordinates, Fintype.prod_sigma]

private def permutationCoefficient (w : Permutations) : ℂ :=
  ∏ i : ι, ((Equiv.Perm.sign (w i) : ℤ) : ℂ) *
    ∏ j : Fin (r i), (-1 : ℂ) ^ j.val

private theorem permutationCoefficient_mul_self (w : Permutations) :
    permutationCoefficient r w * permutationCoefficient r w = 1 := by
  rw [permutationCoefficient, ← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib]
  have hsign : ((Equiv.Perm.sign (w i) : ℤ) : ℂ) *
      ((Equiv.Perm.sign (w i) : ℤ) : ℂ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  simp only [hsign, ← mul_pow, neg_mul_neg, one_mul, one_pow, Finset.prod_const_one]

private theorem coordinateBlockVandermonde_eq_sum (e : Blocks ≃ σ) :
    coordinateBlockVandermonde r e =
      ∑ w : Permutations, monomial (permutationExponents r e w) (permutationCoefficient r w) := by
  have hdet (i : ι) :
      (Matrix.vandermonde (fun a : Fin (r i) => -X (e ⟨i, a⟩) : Fin (r i) → Polynomials)).det =
        ∏ a : Fin (r i), ∏ b : Fin (r i),
          if a < b then X (e ⟨i, a⟩) - X (e ⟨i, b⟩) else 1 := by
    simp only [Matrix.det_vandermonde, neg_sub_neg, ← Finset.prod_filter, Finset.filter_lt_eq_Ioi]
  simp only [coordinateBlockVandermonde, ← hdet, Matrix.det_apply', Matrix.vandermonde_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hpow (i : ι) (j : Fin (r i)) :
      (-X (e ⟨i, w i j⟩) : Polynomials) ^ j.val =
        monomial (Finsupp.single (e ⟨i, w i j⟩) j.val) ((-1 : ℂ) ^ j.val) := by
    rw [← C_mul_X_pow_eq_monomial, map_pow, map_neg, map_one, ← mul_pow, neg_one_mul]
  simp only [hpow, ← monomial_sum_prod]
  have hsign (i : ι) :
      ((Equiv.Perm.sign (w i) : ℤ) : Polynomials) =
        C (((Equiv.Perm.sign (w i) : ℤ) : ℂ)) := by rw [map_intCast]
  simp only [hsign, C_mul_monomial, ← monomial_sum_prod, permutationExponents,
    permutationCoefficient]

/-- The self-pairing is the number of block permutations times the product of
the factorials of the exponents in any determinant term. -/
theorem coordinateGermPolynomialPairing_blockVandermonde [Fintype σ] (e : Blocks ≃ σ) :
    coordinateGermPolynomialPairing (coordinateBlockVandermonde r e)
        (coordinateBlockVandermonde r e) =
      ∏ i : ι, ((r i)! : ℂ) * ∏ j : Fin (r i), (j.val ! : ℂ) := by
  let c : ℂ := ∏ i : ι, ∏ j : Fin (r i), (j.val ! : ℂ)
  have hm (w : Permutations) :
      monomial (permutationExponents r e w) (permutationCoefficient r w) =
        permutationCoefficient r w • monomial (permutationExponents r e w) 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [coordinateBlockVandermonde_eq_sum, map_sum]
  simp only [LinearMap.sum_apply, hm, map_smul, LinearMap.smul_apply, map_sum,
    coordinateGermPolynomialPairing_monomial, (permutationExponents_injective r e).eq_iff,
    permutationExponents_factorials]
  have hsum (w : Permutations) :
      (∑ v : Permutations, permutationCoefficient r v * (if v = w then c else 0)) =
        permutationCoefficient r w * c := by
    simp [mul_ite]
  simp only [smul_eq_mul, hsum, ← mul_assoc,
    permutationCoefficient_mul_self, one_mul, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Fintype.card_pi, Fintype.card_perm, Fintype.card_fin, Nat.cast_prod, c,
    ← Finset.prod_mul_distrib]

end

end Langlands.Analysis

import Langlands.Analysis.CoordinateScalarDifferentialOperator
import Langlands.Analysis.VectorFieldWordCoefficients
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.FreeMonoid.Basic

/-! # Coordinate operators from word combinations -/

noncomputable section

open scoped ContDiff

set_option autoImplicit false

namespace Langlands.Analysis

variable {d n r : ℕ}

local notation "F" => EuclideanSpace ℝ (Fin d)
local notation "𝔢" => EuclideanSpace.basisFun (Fin d) ℝ
local notation "Words" => MonoidAlgebra ℂ (FreeMonoid (Fin n))

/-- The order-at-most-`r` coordinate expression of a finite linear combination of words. -/
def wordCoordinateOperator (V : Fin n → F → F) (P : Words) (r : ℕ) :
    CoordinateScalarOperator F d r where
  basis := (𝔢).toBasis
  coefficient k W x := ∑ w ∈ P.coeff.support,
    P.coeff w * vectorFieldWordCoeff V w.toList k.val W x

/-- The coefficients are smooth on an open set where the vector fields are smooth. -/
theorem contDiffOn_wordCoordinateOperator {V : Fin n → F → F} {S : Set F}
    (hS : IsOpen S) (hV : ∀ i, ContDiffOn ℝ ∞ (V i) S) (P : Words)
    (k : Fin (r + 1)) (W : Fin k.val → Fin d) :
    ContDiffOn ℝ ∞ ((wordCoordinateOperator V P r).coefficient k W) S :=
  ContDiffOn.sum fun w _ ↦
    contDiffOn_const.mul (contDiffOn_vectorFieldWordCoeff hS hV w.toList k.val W)

/-- When all words have length at most `r`, the coordinate expression gives their actual action. -/
theorem wordCoordinateOperator_action {V : Fin n → F → F} {S : Set F} (hS : IsOpen S)
    (hV : ∀ i, ContDiffOn ℝ ∞ (V i) S) {u : F → ℂ} (hu : ContDiffOn ℝ ∞ u S)
    (A : List (Fin n) → F → ℂ) (hA0 : ∀ x ∈ S, A [] x = u x)
    (hAs : ∀ i w, ∀ x ∈ S, A (i :: w) x = fderiv ℝ (A w) x (V i x))
    (P : Words) (hP : ∀ w ∈ P.coeff.support, w.length ≤ r) {x : F} (hx : x ∈ S) :
    (wordCoordinateOperator V P r).action u x =
      ∑ w ∈ P.coeff.support, P.coeff w * A w.toList x := by
  have hsum : ∑ w ∈ P.coeff.support, P.coeff w * A w.toList x =
      ∑ w ∈ P.coeff.support, ∑ k : Fin (r + 1), ∑ W : Fin k.val → Fin d,
        P.coeff w * vectorFieldWordCoeff V w.toList k.val W x *
          iteratedFDeriv ℝ k.val u x (fun j ↦ 𝔢 (W j)) := by
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [vectorFieldWord_expansion hS hV hu A hA0 hAs w.toList r (hP w hw) x hx,
      ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
  rw [hsum, Finset.sum_comm (s := P.coeff.support)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm (s := P.coeff.support)]
  refine Finset.sum_congr rfl fun W _ ↦ ?_
  simp only [wordCoordinateOperator, Finset.sum_mul, OrthonormalBasis.coe_toBasis]

private theorem wordSymbol_of_length (V : Fin n → F → F) (x : F) (ξ : F →L[ℝ] ℝ)
    (w : List (Fin n)) (hw : w.length = r) :
    ∑ W : Fin r → Fin d, vectorFieldWordCoeff V w r W x *
      ∏ j : Fin r, (ξ (𝔢 (W j)) : ℂ) = (w.map fun i ↦ (ξ (V i x) : ℂ)).prod := by
  subst r
  exact vectorFieldWordCoeff_symbol V x ξ w

/-- For words of a common length, the principal symbol evaluates each letter on the covector. -/
theorem wordCoordinateOperator_principalSymbol (V : Fin n → F → F) (P : Words)
    (hP : ∀ w ∈ P.coeff.support, w.length = r) (x : F) (ξ : F →L[ℝ] ℝ) :
    (wordCoordinateOperator V P r).principalSymbol x ξ =
      MonoidAlgebra.lift ℂ ℂ _ (FreeMonoid.lift fun i ↦ (ξ (V i x) : ℂ)) P := by
  simp only [CoordinateScalarOperator.principalSymbol, wordCoordinateOperator,
    OrthonormalBasis.coe_toBasis, Fin.val_last, Finset.sum_mul, MonoidAlgebra.lift_apply,
    Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [wordSymbol_of_length V x ξ w.toList (hP w hw)]
  rw [← FreeMonoid.lift_ofList, FreeMonoid.ofList_toList]

end Langlands.Analysis

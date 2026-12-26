import Langlands.Endoscopy.Weighted.AffineFamily

/-! # Differentiating after specialization of an affine family -/

noncomputable section

namespace Langlands.Endoscopy.Weighted.AffineFamily
open MvPolynomial

variable {τ ξ ι k K Ω : Type*} [Field k] [Field K] [Algebra k K]
  [Field Ω] [Algebra K Ω] (A : AffineFamily τ ξ ι K) [Fintype ι] (Y : ι → K)

/-- Substitute a tuple of constants for the parameters. -/
def specialize (i : τ) : MvPolynomial ξ K :=
  A.base i + ∑ j, A.coeff i j * C (Y j)

theorem eval_specialize (z : ξ → Ω) (i : τ) :
    aeval (Sum.elim z (algebraMap K Ω ∘ Y)) (A.polynomial i) =
      aeval z (A.specialize Y i) := by
  simp only [eval_polynomial, specialize, map_add, map_sum, map_mul, aeval_C, Function.comp_apply]

variable [Fintype ξ] (v : ξ → MvPolynomial ξ K)

theorem along_add (p q : MvPolynomial ξ K) :
    along v (p + q) = along v p + along v q := by
  simp only [along, map_add, add_mul, Finset.sum_add_distrib]

theorem along_mul (p q : MvPolynomial ξ K) :
    along v (p * q) = along v p * q + p * along v q := by
  simp only [along, pderiv_mul, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum,
    mul_assoc, mul_comm q]

theorem along_specialize (i : τ) :
    along v (A.specialize Y i) = (A.velocity v).specialize Y i := by
  rw [specialize, along_add]
  change _ = along v (A.base i) + ∑ j, along v (A.coeff i j) * C (Y j)
  congr 1
  simp only [along, map_sum, pderiv_mul, pderiv_C, mul_zero, add_zero, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

variable [Fintype τ] (f : MvPolynomial τ k)

theorem along_aeval (F : τ → MvPolynomial ξ K) :
    along v (aeval F f) = ∑ i, aeval F (pderiv i f) * along v (F i) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [along, MvPolynomial.algebraMap_apply]
  | add p q hp hq =>
    simp only [map_add, along_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    rw [map_mul, aeval_X, along_mul, hp, Finset.sum_mul]
    simp only [pderiv_mul, map_add, map_mul, aeval_X, add_mul, Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _
    · rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hi
        simp [pderiv_X_of_ne (Ne.symm hi)]
      · simp

variable [Algebra k Ω] [IsScalarTower k K Ω]

omit [Fintype ξ] [Fintype τ] in
theorem eval_value (z : ξ → Ω) :
    aeval (Sum.elim z (algebraMap K Ω ∘ Y)) (aeval A.polynomial f) =
      aeval z (aeval (A.specialize Y) f) := by
  let P : PolynomialJet τ (ξ ⊕ ι) K := ⟨A.polynomial, A.polynomial⟩
  let Q : PolynomialJet τ ξ K := ⟨A.specialize Y, A.specialize Y⟩
  rw [P.eval_substitution _ f, Q.eval_substitution _ f]
  simp only [P, Q, eval_specialize]

theorem eval_direction (z : ξ → Ω) :
    aeval (Sum.elim z (algebraMap K Ω ∘ Y)) ((A.jet v).direction f) =
      aeval z (along v (aeval (A.specialize Y) f)) := by
  simp only [PolynomialJet.direction, jet, along_aeval, along_specialize, map_sum, map_mul,
    eval_value, eval_specialize]

end Langlands.Endoscopy.Weighted.AffineFamily

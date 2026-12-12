import Mathlib.RingTheory.WittVector.Defs
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-! # Coordinate weights of the Witt structure polynomials -/

open MvPolynomial
open scoped BigOperators

namespace Langlands.WittCovector

variable {p : ℕ} [Fact p.Prime] {ι : Type*}

/-- Give Witt coordinate `i` weight `p ^ i`, multiplied by the weight
of its input. Inputs of weight zero can be left unrestricted. -/
def coordinateWeight (p : ℕ) (d : ι → ℕ) (i : ι × ℕ) : ℕ := d i.1 * p ^ i.2

omit [Fact p.Prime] in
@[simp]
theorem coordinateWeight_one :
    coordinateWeight p (fun _ : ι => 1) = fun i => p ^ i.2 := by
  funext i
  exact one_mul _

omit [Fact p.Prime] in
private theorem rename_wittPolynomial_weighted (d : ι → ℕ) (b : ι) (n : ℕ) :
    IsWeightedHomogeneous (coordinateWeight p d)
      (rename (fun i => (b, i)) (wittPolynomial p ℚ n)) (d b * p ^ n) := by
  rw [wittPolynomial_eq_sum_C_mul_X_pow, map_sum]
  apply IsWeightedHomogeneous.sum
  intro i hi
  simp only [map_mul, rename_C, map_pow, rename_X]
  rw [← (C : ℚ →+* MvPolynomial (ι × ℕ) ℚ).map_pow]
  have h := ((isWeightedHomogeneous_X (R := ℚ)
    (coordinateWeight p d) (b, i)).pow (p ^ (n - i))).C_mul ((p : ℚ) ^ i)
  convert h using 1
  change d b * p ^ n = p ^ (n - i) * (d b * p ^ i)
  rw [mul_left_comm (p ^ (n - i)), ← pow_add,
    Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]

private theorem wittStructureRat_weighted {w : ι × ℕ → ℕ} {φ : MvPolynomial ι ℚ}
    (hφ : ∀ n : ℕ, IsWeightedHomogeneous w
      (bind₁ (fun b => rename (fun i => (b, i)) (wittPolynomial p ℚ n)) φ) (p ^ n))
    (n : ℕ) : IsWeightedHomogeneous w (wittStructureRat p φ n) (p ^ n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [wittStructureRat_rec]
    apply (IsWeightedHomogeneous.sub (hφ n) ?_).C_mul
    apply IsWeightedHomogeneous.sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have h := ((ih i hi').pow (p ^ (n - i))).C_mul ((p : ℚ) ^ i)
    change IsWeightedHomogeneous w _ (p ^ (n - i) * p ^ i) at h
    rwa [← pow_add, Nat.sub_add_cancel hi'.le] at h

private theorem wittStructureInt_weighted {w : ι × ℕ → ℕ} {φ : MvPolynomial ι ℤ}
    (hφ : ∀ n : ℕ, IsWeightedHomogeneous w
      (bind₁ (fun b => rename (fun i => (b, i)) (wittPolynomial p ℚ n))
        (MvPolynomial.map (Int.castRingHom ℚ) φ)) (p ^ n))
    (n : ℕ) : IsWeightedHomogeneous w (wittStructureInt p φ n) (p ^ n) := by
  have hw := wittStructureRat_weighted (p := p) hφ n
  rw [← map_wittStructureInt] at hw
  intro s hs
  apply hw (d := s)
  rw [MvPolynomial.coeff_map]
  change ((wittStructureInt p φ n).coeff s : ℚ) ≠ 0
  exact Int.cast_ne_zero.mpr hs

/-- Every monomial of the `n`th Witt sum coordinate has weight `p ^ n`
for the coordinate weights `p ^ i` on both inputs. -/
theorem wittAdd_weighted (n : ℕ) :
    IsWeightedHomogeneous (fun i : Fin 2 × ℕ => p ^ i.2) (WittVector.wittAdd p n) (p ^ n) := by
  unfold WittVector.wittAdd
  apply wittStructureInt_weighted
  intro j
  simp only [map_add, map_X, bind₁_X_right]
  exact (by simpa only [coordinateWeight_one, one_mul] using
    rename_wittPolynomial_weighted (p := p) (fun _ : Fin 2 => 1) 0 j :
    IsWeightedHomogeneous (fun i : Fin 2 × ℕ => p ^ i.2)
      (rename (fun i => ((0 : Fin 2), i)) (wittPolynomial p ℚ j)) (p ^ j)).add
        (by simpa only [coordinateWeight_one, one_mul] using
          rename_wittPolynomial_weighted (p := p) (fun _ : Fin 2 => 1) 1 j)

/-- Weighting the entries of just one factor in Witt multiplication
gives weight `p ^ n` in each monomial of coordinate `n`. -/
theorem wittMul_weighted_factor (b : Fin 2) (n : ℕ) :
    IsWeightedHomogeneous (coordinateWeight p (fun i : Fin 2 => if i = b then 1 else 0))
      (WittVector.wittMul p n) (p ^ n) := by
  unfold WittVector.wittMul
  apply wittStructureInt_weighted
  intro j
  simp only [map_mul, map_X, bind₁_X_right]
  have h := (rename_wittPolynomial_weighted (p := p) (fun i : Fin 2 => if i = b then 1 else 0) 0 j).mul
    (rename_wittPolynomial_weighted (p := p) (fun i : Fin 2 => if i = b then 1 else 0) 1 j)
  fin_cases b <;> simpa using h

/-- Every monomial of Witt negation has the weight of its output coordinate. -/
theorem wittNeg_weighted (n : ℕ) :
    IsWeightedHomogeneous (fun i : Fin 1 × ℕ => p ^ i.2) (WittVector.wittNeg p n) (p ^ n) := by
  unfold WittVector.wittNeg
  apply wittStructureInt_weighted
  intro j
  simp only [map_neg, map_X, bind₁_X_right]
  simpa only [coordinateWeight_one, one_mul] using
    (rename_wittPolynomial_weighted (p := p) (fun _ : Fin 1 => 1) 0 j).neg

end Langlands.WittCovector

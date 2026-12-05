import Langlands.Algebra.EulerEndomorphismCoinvariants
import Langlands.Algebra.RankOneMatrixBalancedEnveloping
import Langlands.Algebra.RankOneMatrixIwasawa
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-! # Middle-coordinate weights of the positive Witt enveloping algebra -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Algebra.RankOneMatrix

open Langlands.Algebra (endomorphismCommutator)
open UniversalEnvelopingAlgebra (lift lift_ι_apply)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V] {a b : ι}

local notation "Mat" => Matrix ι ι ℂ
local notation "m" => Fintype.card (Middle a b)
local notation "E" => Module.End ℂ V
local notation "jₙ" => UniversalEnvelopingAlgebra.ι ℂ

private def middleValues (a b : ι) (t : Fin (Fintype.card (Middle a b)) → ℂ) (i : ι) : ℂ :=
  if hi : i ≠ a ∧ i ≠ b then t ((middleCoordinate a b).symm ⟨i, hi⟩) else 0

/-- Diagonal matrix with the given entries at the middle coordinates and zero at
the two isotropic coordinates. -/
def middleDiagonal (a b : ι) (t : Fin (Fintype.card (Middle a b)) → ℂ) : Mat :=
  Matrix.diagonal (middleValues a b t)

private theorem middleValues_left (t : Fin m → ℂ) : middleValues a b t a = 0 := by
  simp [middleValues]

private theorem middleValues_right (t : Fin m → ℂ) : middleValues a b t b = 0 := by
  simp [middleValues]

private theorem middleValues_middle (t : Fin m → ℂ) (i : Fin m) :
    middleValues a b t (middleCoordinate a b i) = t i := by
  rw [middleValues, dite_eq_left (middleCoordinate a b i).2]
  exact congrArg t ((middleCoordinate a b).symm_apply_apply i)

theorem middleDiagonal_mem_compact (t : Fin m → ℂ) : middleDiagonal a b t ∈ compact a b := by
  rw [mem_compact]
  have hv (i : ι) : middleValues a b t (Equiv.swap a b i) = middleValues a b t i := by
    by_cases ha : i = a
    · subst i
      rw [Equiv.swap_apply_left, middleValues_left, middleValues_right]
    · by_cases hb : i = b
      · subst i
        rw [Equiv.swap_apply_right, middleValues_left, middleValues_right]
      · rw [Equiv.swap_apply_of_ne_of_ne ha hb]
  ext i j
  simp only [swapCoordinates_apply, middleDiagonal, Matrix.diagonal_apply,
    (Equiv.swap a b).injective.eq_iff, hv]

theorem exists_linearIndependent_middleValues (a b : ι) :
    ∃ t : Fin (Fintype.card (Middle a b)) → ℂ, LinearIndependent ℚ t := by
  generalize Fintype.card (Middle a b) = s
  induction s with
  | zero => exact ⟨Fin.elim0, linearIndependent_empty_type⟩
  | succ n ih =>
    obtain ⟨v, hv⟩ := ih
    have hr : (n : Cardinal) < Module.rank ℚ ℂ := by
      rw [Complex.rank_rat_complex]
      exact Cardinal.natCast_lt_aleph0.trans Cardinal.aleph0_lt_continuum
    obtain ⟨x, hx⟩ := exists_linearIndependent_cons_of_lt_rank hv hr
    exact ⟨Fin.cons x v, hx⟩

/-- The middle-diagonal weight of a monomial is the sum of the differences
of lower and upper exponents times the corresponding diagonal values. -/
def middleMonomialWeight (t : Fin m → ℂ) (u v : Fin m → ℕ) : ℂ :=
  ∑ i, ((v i : ℂ) - (u i : ℂ)) * t i

theorem eq_of_middleMonomialWeight_eq_zero {t : Fin m → ℂ} (ht : LinearIndependent ℚ t)
    {u v : Fin m → ℕ} (h : middleMonomialWeight t u v = 0) : u = v := by
  have hr : ∑ i, ((v i : ℚ) - (u i : ℚ)) • t i = 0 := by
    simpa [middleMonomialWeight, Rat.smul_def, Rat.cast_sub] using h
  have hz := Fintype.linearIndependent_iff.mp ht _ hr
  funext i
  have he : (v i : ℚ) = (u i : ℚ) := sub_eq_zero.mp (hz i)
  exact_mod_cast he.symm

private theorem commutator_mul_weight (D F G : E) (x y : ℂ)
    (hF : endomorphismCommutator D F = x • F) (hG : endomorphismCommutator D G = y • G) :
    endomorphismCommutator D (F * G) = (x + y) • (F * G) := by
  change D * F - F * D = x • F at hF
  change D * G - G * D = y • G at hG
  change D * (F * G) - (F * G) * D = _
  calc
    _ = (D * F - F * D) * G + F * (D * G - G * D) := by noncomm_ring
    _ = _ := by rw [hF, hG, smul_mul_assoc, mul_smul_comm, add_smul]

private theorem commutator_pow_weight (D F : E) (x : ℂ) (p : ℕ)
    (hF : endomorphismCommutator D F = x • F) :
    endomorphismCommutator D (F ^ p) = (p * x) • F ^ p := by
  induction p with
  | zero => simp [endomorphismCommutator, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
  | succ p ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact commutator_mul_weight D _ _ _ _ ih hF

private theorem commutator_list_weight (D : E) {s : ℕ} (f : Fin s → E) (w : Fin s → ℂ)
    (hw : ∀ i, endomorphismCommutator D (f i) = w i • f i) :
    endomorphismCommutator D (List.ofFn f).prod = (∑ i, w i) • (List.ofFn f).prod := by
  induction s with
  | zero => simp [endomorphismCommutator, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
  | succ s ih =>
    rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ]
    exact commutator_mul_weight _ _ _ _ _ (hw 0)
      (ih (f ∘ Fin.succ) (w ∘ Fin.succ) (fun i => hw i.succ))

variable (π : Matrix ι ι ℂ →ₗ⁅ℂ⁆ Module.End ℂ V)

private abbrev positiveAction : UniversalEnvelopingAlgebra ℂ (positive a b) →ₐ[ℂ] E :=
  lift ℂ (π.comp (positive a b).incl)

private theorem diagonal_lie_to_commutator (f : ι → ℂ) (X : Mat) (c : ℂ)
    (h : ⁅Matrix.diagonal f, X⁆ = c • X) :
    endomorphismCommutator (π (Matrix.diagonal f)) (π X) = c • π X := by
  change ⁅π (Matrix.diagonal f), π X⁆ = _
  rw [← π.map_lie, h, map_smul]

private theorem middleDiagonal_central_weight (hab : a ≠ b) (t : Fin m → ℂ) :
    endomorphismCommutator (π (middleDiagonal a b t)) (π (centralRoot hab : Mat)) =
      (0 : ℂ) • π (centralRoot hab : Mat) := by
  apply diagonal_lie_to_commutator
  simp [lie_diagonal_centralRoot, middleValues_left, middleValues_right]

private theorem middleDiagonal_upper_weight (t : Fin m → ℂ) (i : Fin m) :
    endomorphismCommutator (π (middleDiagonal a b t))
        (π (upperRoot (middleCoordinate a b i) : Mat)) =
      (-t i) • π (upperRoot (middleCoordinate a b i) : Mat) := by
  apply diagonal_lie_to_commutator
  simp [lie_diagonal_upperRoot, middleValues_left, middleValues_middle]

private theorem middleDiagonal_lower_weight (hab : a ≠ b) (t : Fin m → ℂ) (i : Fin m) :
    endomorphismCommutator (π (middleDiagonal a b t))
        (π (lowerRoot hab (middleCoordinate a b i) : Mat)) =
      t i • π (lowerRoot hab (middleCoordinate a b i) : Mat) := by
  apply diagonal_lie_to_commutator
  simp [lie_diagonal_lowerRoot, middleValues_middle, middleValues_right]

theorem middleDiagonal_positiveRootMonomial_weight (hab : a ≠ b) (t : Fin m → ℂ)
    (c : ℕ) (u v : Fin m → ℕ) :
    endomorphismCommutator (π (middleDiagonal a b t))
        (positiveAction π (positiveRootMonomial hab c u v)) =
      middleMonomialWeight t u v • positiveAction π (positiveRootMonomial hab c u v) := by
  let D := π (middleDiagonal a b t)
  let x (i : Fin m) := π (upperRoot (middleCoordinate a b i) : Mat)
  let y (i : Fin m) := π (lowerRoot hab (middleCoordinate a b i) : Mat)
  let z := π (centralRoot hab : Mat)
  have hz : endomorphismCommutator D z = (0 : ℂ) • z := middleDiagonal_central_weight π hab t
  have hx (i : Fin m) : endomorphismCommutator D (x i) = (-t i) • x i :=
    middleDiagonal_upper_weight π t i
  have hy (i : Fin m) : endomorphismCommutator D (y i) = t i • y i :=
    middleDiagonal_lower_weight π hab t i
  have hsum : (∑ i, (u i : ℂ) * -t i) + (∑ i, (v i : ℂ) * t i) =
      middleMonomialWeight t u v := by
    rw [← Finset.sum_add_distrib, middleMonomialWeight]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hz' : endomorphismCommutator D (z ^ c) = (0 : ℂ) • z ^ c := by
    simpa only [mul_zero] using commutator_pow_weight D z 0 c hz
  have hu := commutator_list_weight D (fun i => x i ^ u i) (fun i => (u i : ℂ) * -t i)
    (fun i => commutator_pow_weight D _ _ _ (hx i))
  have hv := commutator_list_weight D (fun i => y i ^ v i) (fun i => (v i : ℂ) * t i)
    (fun i => commutator_pow_weight D _ _ _ (hy i))
  have h := commutator_mul_weight D _ _ _ _ hz' (commutator_mul_weight D _ _ _ _ hu hv)
  rw [zero_add, hsum] at h
  simp only [positiveRootMonomial, map_mul, map_pow, map_list_prod, List.map_ofFn,
    Function.comp_def, lift_ι_apply]
  change endomorphismCommutator D
      (z ^ c * ((List.ofFn fun i => x i ^ u i).prod * (List.ofFn fun i => y i ^ v i).prod)) =
    middleMonomialWeight t u v •
      (z ^ c * ((List.ofFn fun i => x i ^ u i).prod * (List.ofFn fun i => y i ^ v i).prod))
  exact h

theorem middleDiagonal_balancedRootGenerators_commute (hab : a ≠ b) (t : Fin m → ℂ)
    {B : UniversalEnvelopingAlgebra ℂ (positive a b)} (hB : B ∈ balancedRootGenerators hab) :
    Commute (π (middleDiagonal a b t)) (positiveAction π B) := by
  rw [commute_iff_eq, ← sub_eq_zero]
  change endomorphismCommutator (π (middleDiagonal a b t)) (positiveAction π B) = 0
  rcases hB with (rfl | ⟨i, rfl⟩)
  · rw [lift_ι_apply]
    exact (middleDiagonal_central_weight π hab t).trans (zero_smul _ _)
  · rw [map_mul, lift_ι_apply, lift_ι_apply]
    change endomorphismCommutator (π (middleDiagonal a b t))
      (π (upperRoot (middleCoordinate a b i) : Mat) *
        π (lowerRoot hab (middleCoordinate a b i) : Mat)) = 0
    have h := commutator_mul_weight _ _ _ _ _
      (middleDiagonal_upper_weight π t i) (middleDiagonal_lower_weight π hab t i)
    simpa only [neg_add_cancel, zero_smul] using h

theorem split_balancedRootGenerators_weight (hab : a ≠ b)
    {B : UniversalEnvelopingAlgebra ℂ (positive a b)}
    (hB : B ∈ balancedRootGenerators hab) :
    endomorphismCommutator (π (splitElement a b)) (positiveAction π B) =
      (2 : ℂ) • positiveAction π B := by
  rcases hB with (rfl | ⟨i, rfl⟩)
  · simp only [lift_ι_apply]
    change endomorphismCommutator (π (Matrix.diagonal _)) (π _) = _
    apply diagonal_lie_to_commutator
    exact lie_splitElement_centralRoot hab
  · rw [map_mul]
    have hx : endomorphismCommutator (π (splitElement a b))
        (positiveAction π (jₙ (upperRoot (middleCoordinate a b i)))) =
        (1 : ℂ) • positiveAction π (jₙ (upperRoot (middleCoordinate a b i))) := by
      rw [lift_ι_apply]
      change endomorphismCommutator (π (Matrix.diagonal _)) (π _) = _
      apply diagonal_lie_to_commutator
      simp [lie_diagonal_upperRoot, weight, (middleCoordinate a b i).2.1,
        (middleCoordinate a b i).2.2]
    have hy : endomorphismCommutator (π (splitElement a b))
        (positiveAction π (jₙ (lowerRoot hab (middleCoordinate a b i)))) =
        (1 : ℂ) • positiveAction π (jₙ (lowerRoot hab (middleCoordinate a b i))) := by
      rw [lift_ι_apply]
      change endomorphismCommutator (π (Matrix.diagonal _)) (π _) = _
      apply diagonal_lie_to_commutator
      simp [lie_diagonal_lowerRoot, weight, hab.symm, (middleCoordinate a b i).2.1,
        (middleCoordinate a b i).2.2]
    simpa only [one_add_one_eq_two] using commutator_mul_weight _ _ _ 1 1 hx hy

end Langlands.Algebra.RankOneMatrix

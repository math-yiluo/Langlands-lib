import Langlands.Algebra.RankOneEnvelopingGeneration
import Langlands.Algebra.RankOneMatrixIwasawa
import Langlands.Representation.Archimedean.RealJacquetFiniteGenerationProof
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # The trace Casimir in the rank-one Iwasawa sum -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Algebra.RankOneMatrix

open UniversalEnvelopingAlgebra
open Langlands.Algebra.UniversalEnveloping
open Langlands.Archimedean.InfinitesimalCharacter (envInduction)
open Langlands.Archimedean.RealJacquetFiniteGeneration (commute_trace_pow)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ}

local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "U" => UniversalEnvelopingAlgebra ℂ Mat
local notation "j" => (ι ℂ)

private abbrev E (i k : Fin n) : Mat := Matrix.single i k 1

private def generators (n : ℕ) :
    Matrix (Fin n) (Fin n) (UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)) :=
  Matrix.of fun i k => ι ℂ (E i k)

/-- The trace of the square of the matrix of enveloping generators. -/
def traceSquare (n : ℕ) : UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ) :=
  Matrix.trace (generators n ^ 2)

theorem traceSquare_eq_sum (n : ℕ) :
    traceSquare n = ∑ i : Fin n, ∑ k : Fin n, j (E i k) * j (E k i) := by
  simp only [traceSquare, pow_two, Matrix.trace, Matrix.diag, Matrix.mul_apply, generators,
    Matrix.of_apply]

private theorem single_mul_single_one (a b i k : Fin n) :
    E a b * E i k = if b = i then E a k else 0 := by
  by_cases h : b = i
  · subst i
    simp
  · simp [h]

private theorem generators_commutator (a b i k : Fin n) :
    generators n a b * generators n i k - generators n i k * generators n a b =
      (if b = i then generators n a k else 0) -
        (if k = a then generators n i b else 0) := by
  change ⁅j (E a b), j (E i k)⁆ = _
  rw [← LieHom.map_lie, Ring.lie_def, single_mul_single_one, single_mul_single_one, map_sub]
  by_cases h₁ : b = i <;> by_cases h₂ : k = a <;> simp [h₁, h₂, generators]

variable (n) in
theorem traceSquare_mem_center :
    traceSquare n ∈ Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)) := by
  rw [Subalgebra.mem_center_iff]
  have hg (i k : Fin n) : Commute (j (E i k)) (traceSquare n) :=
    commute_trace_pow (generators n) generators_commutator i k 2
  intro u
  change Commute u (traceSquare n)
  induction u using envInduction with
  | algebraMap c => exact Algebra.commutes c _
  | ι X =>
    have hX : X = ∑ i : Fin n, ∑ k : Fin n, X i k • E i k := by
      simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using (Matrix.matrix_eq_sum_single X)
    rw [hX, map_sum]
    exact Commute.sum_left _ _ _ fun i _ => by
      rw [map_sum]
      exact Commute.sum_left _ _ _ fun k _ => by
        rw [map_smul]
        exact (hg i k).smul_left _
  | mul u v hu hv => exact hu.mul_left hv
  | add u v hu hv => exact hu.add_left hv

variable {a b : Fin n}

private def splitCoefficient (a b : Fin n) (X : Mat) : ℂ := (X a a - X b b) / 2

private theorem splitCoefficient_sum (hab : a ≠ b) (P : positive a b) (c : ℂ) (Q : compact a b) :
    splitCoefficient a b ((P : Mat) + c • splitElement a b + (Q : Mat)) = c := by
  have hP i : (P : Mat) i i = 0 := mem_positive.mp P.2 i i le_rfl
  have hQ : (Q : Mat) a a = Q.val b b := by
    have h := congrArg (fun X : Mat => X a a) (mem_compact.mp Q.2)
    simpa [swapCoordinates_apply] using h.symm
  simp [splitCoefficient, Matrix.add_apply, Matrix.smul_apply, splitElement, hab, hP, hQ]

private theorem rankOneQuadraticRemainder_mkQ_mul (hab : a ≠ b) (X Y : Mat) :
    (rankOneQuadraticRemainder (positive a b) (compact a b)).mkQ (j X * j Y) =
      (splitCoefficient a b X * splitCoefficient a b Y) •
        (rankOneQuadraticRemainder (positive a b) (compact a b)).mkQ
          (j (splitElement a b) * j (splitElement a b)) := by
  let R := rankOneQuadraticRemainder (positive a b) (compact a b)
  let H := splitElement a b
  have hpos (P : positive a b) (Z : Mat) : R.mkQ (j (P : Mat) * j Z) = 0 :=
    (Submodule.Quotient.mk_eq_zero R).mpr
      (positive_mul_mem_rankOneQuadraticRemainder _ _ P Z)
  have hpos' (P : positive a b) (Z : Mat) : R.mkQ (j Z * j (P : Mat)) = 0 :=
    (Submodule.Quotient.mk_eq_zero R).mpr
      (reverse_mul_mem_rankOneQuadraticRemainder _ _
        (positive_mul_mem_rankOneQuadraticRemainder _ _ P Z))
  have hcomp (Z : Mat) (Q : compact a b) : R.mkQ (j Z * j (Q : Mat)) = 0 :=
    (Submodule.Quotient.mk_eq_zero R).mpr (mul_compact_mem_rankOneQuadraticRemainder _ _ Z Q)
  have hcomp' (Q : compact a b) (Z : Mat) : R.mkQ (j (Q : Mat) * j Z) = 0 :=
    (Submodule.Quotient.mk_eq_zero R).mpr
      (reverse_mul_mem_rankOneQuadraticRemainder _ _
        (mul_compact_mem_rankOneQuadraticRemainder _ _ Z Q))
  change R.mkQ (j X * j Y) = _ • R.mkQ (j H * j H)
  have hleft (Z T : Mat) :
      R.mkQ (j Z * j T) = splitCoefficient a b Z • R.mkQ (j H * j T) := by
    obtain ⟨P, c, Q, rfl⟩ := exists_positive_smul_splitElement_add_compact hab Z
    rw [splitCoefficient_sum hab]
    simp only [map_add, map_smul, add_mul, smul_mul_assoc, hpos, hcomp', zero_add, add_zero, H]
  have hright (Z T : Mat) :
      R.mkQ (j Z * j T) = splitCoefficient a b T • R.mkQ (j Z * j H) := by
    obtain ⟨P, c, Q, rfl⟩ := exists_positive_smul_splitElement_add_compact hab T
    rw [splitCoefficient_sum hab]
    simp only [map_add, map_smul, mul_add, mul_smul_comm, hpos', hcomp, zero_add, add_zero, H]
  rw [hleft X Y, hright H Y, mul_smul]

private theorem splitCoefficient_single_of_ne {i k : Fin n} (hik : i ≠ k) :
    splitCoefficient a b (E i k) = 0 := by
  have h (t : Fin n) : ¬ (i = t ∧ k = t) := fun h => hik (h.1.trans h.2.symm)
  simp [splitCoefficient, h]

private theorem splitCoefficient_single_diag (hab : a ≠ b) (i : Fin n) :
    splitCoefficient a b (E i i) =
      (if i = a then (1 / 2 : ℂ) else 0) - (if i = b then (1 / 2 : ℂ) else 0) := by
  by_cases ha : i = a
  · subst i
    simp [splitCoefficient, hab]
  · by_cases hb : i = b
    · subst i
      simp [splitCoefficient, hab.symm, neg_div]
    · simp [splitCoefficient, ha, hb]

private theorem sum_splitCoefficient_mul (hab : a ≠ b) :
    ∑ i : Fin n, ∑ k : Fin n, splitCoefficient a b (E i k) *
      splitCoefficient a b (E k i) = (1 / 2 : ℂ) := by
  have hrow (i : Fin n) :
      (∑ k : Fin n, splitCoefficient a b (E i k) * splitCoefficient a b (E k i)) =
        splitCoefficient a b (E i i) ^ 2 := by
    rw [pow_two]
    apply Finset.sum_eq_single i
    · intro k _ hki
      rw [splitCoefficient_single_of_ne hki.symm, zero_mul]
    · simp
  simp_rw [hrow, splitCoefficient_single_diag hab]
  have hdiag (i : Fin n) :
      ((if i = a then (1 / 2 : ℂ) else 0) - (if i = b then (1 / 2 : ℂ) else 0)) ^ 2 =
        (if i = a then (1 / 4 : ℂ) else 0) + (if i = b then (1 / 4 : ℂ) else 0) := by
    by_cases ha : i = a
    · subst i
      norm_num [hab]
    · by_cases hb : i = b
      · subst i
        norm_num [hab.symm]
      · norm_num [ha, hb]
  simp_rw [hdiag, Finset.sum_add_distrib]
  simp
  norm_num

/-- Modulo positive and compact quadratic terms the trace Casimir is half the square of
the split element. -/
theorem traceSquare_sub_splitSquare_mem (hab : a ≠ b) :
    traceSquare n - (1 / 2 : ℂ) • (j (splitElement a b) * j (splitElement a b)) ∈
      rankOneQuadraticRemainder (positive a b) (compact a b) := by
  let R := rankOneQuadraticRemainder (positive a b) (compact a b)
  change _ ∈ R
  apply (Submodule.Quotient.mk_eq_zero R).mp
  change R.mkQ _ = 0
  rw [map_sub, map_smul, sub_eq_zero, traceSquare_eq_sum, map_sum]
  simp_rw [map_sum]
  calc
    _ = ∑ i : Fin n, ∑ k : Fin n,
          (splitCoefficient a b (E i k) * splitCoefficient a b (E k i)) •
            R.mkQ (j (splitElement a b) * j (splitElement a b)) :=
      Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun k _ => rankOneQuadraticRemainder_mkQ_mul hab (E i k) (E k i)
    _ = _ := by
      rw [← sum_splitCoefficient_mul hab]
      simp_rw [Finset.sum_smul]

theorem lie_splitElement_mem_positive (X : positive a b) :
    ⁅splitElement a b, (X : Mat)⁆ ∈ positive a b := by
  intro i k hik
  rw [lie_splitElement_apply, mem_positive.mp X.2 i k hik, mul_zero]

end Langlands.Algebra.RankOneMatrix

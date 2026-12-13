import Langlands.Algebra.AdjointCharacteristicCoefficients
import Mathlib.Algebra.Lie.Rank
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # The real adjoint discriminant -/

noncomputable section

open LieAlgebra Module

set_option autoImplicit false

namespace Langlands.Algebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]

/-- The absolute coefficient at the Lie algebra rank in the
characteristic polynomial of the adjoint endomorphism. -/
def realAdjointDiscriminant (x : L) : ℝ :=
  |(ad ℝ L x).charpoly.coeff (LieAlgebra.rank ℝ L)|

/-- The reciprocal square root of the real adjoint discriminant,
with value zero where the discriminant vanishes. -/
def inverseSqrtRealAdjointDiscriminant (x : L) : ℝ :=
  (Real.sqrt (realAdjointDiscriminant x))⁻¹

theorem realAdjointDiscriminant_nonneg (x : L) : 0 ≤ realAdjointDiscriminant x := abs_nonneg _

theorem inverseSqrtRealAdjointDiscriminant_nonneg (x : L) :
    0 ≤ inverseSqrtRealAdjointDiscriminant x := inv_nonneg.mpr (Real.sqrt_nonneg _)

theorem realAdjointDiscriminant_ne_zero_iff (x : L) :
    realAdjointDiscriminant x ≠ 0 ↔ LieAlgebra.IsRegular ℝ x := by
  let b := Module.finBasis ℝ L
  have h := isRegular_iff_coeff_polyCharpoly_rank_ne_zero ℝ b x
  change IsRegular ℝ x ↔
    MvPolynomial.eval (b.repr x) (adjointCharacteristicCoefficient b (LieAlgebra.rank ℝ L)) ≠ 0 at h
  rw [eval_adjointCharacteristicCoefficient] at h
  exact (abs_ne_zero).trans h.symm

theorem realAdjointDiscriminant_lieEquiv (e : L ≃ₗ⁅ℝ⁆ L) (x : L) :
    realAdjointDiscriminant (e x) = realAdjointDiscriminant x := by
  have h := eval_adjointCharacteristicCoefficient_apply_equiv (Module.finBasis ℝ L)
    (LieAlgebra.rank ℝ L) e x
  rw [eval_adjointCharacteristicCoefficient, eval_adjointCharacteristicCoefficient] at h
  exact congrArg abs h

theorem inverseSqrtRealAdjointDiscriminant_lieEquiv (e : L ≃ₗ⁅ℝ⁆ L) (x : L) :
    inverseSqrtRealAdjointDiscriminant (e x) = inverseSqrtRealAdjointDiscriminant x := by
  simp only [inverseSqrtRealAdjointDiscriminant, realAdjointDiscriminant_lieEquiv]

theorem realAdjointDiscriminant_add_center {z : L} (hz : z ∈ center ℝ L) (x : L) :
    realAdjointDiscriminant (z + x) = realAdjointDiscriminant x := by
  have hz' : ad ℝ L z = 0 := LinearMap.ext fun y => by
    change ⁅z, y⁆ = 0
    rw [← lie_skew, (LieModule.mem_maxTrivSubmodule ℝ L L z).mp hz y, neg_zero]
  simp only [realAdjointDiscriminant, map_add, hz', zero_add]

private theorem eval_coordinate_mul_of_isHomogeneous {ι : Type*} {p : MvPolynomial ι ℝ} {d : ℕ}
    (hp : p.IsHomogeneous d) (t : ℝ) (v : ι → ℝ) :
    MvPolynomial.eval (fun i => t * v i) p = t ^ d * MvPolynomial.eval v p := by
  classical
  have hsum (u : ι → ℝ) : MvPolynomial.eval u p =
      ∑ m ∈ p.support, p.coeff m * m.prod fun i n => u i ^ n := by
    simpa only [map_sum, MvPolynomial.eval_monomial] using congrArg (MvPolynomial.eval u) p.as_sum
  rw [hsum, hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← hp.degree_eq_sum_deg_support hm]
  ring

theorem realAdjointDiscriminant_smul (t : ℝ) (x : L) :
    realAdjointDiscriminant (t • x) =
      |t| ^ (Module.finrank ℝ L - LieAlgebra.rank ℝ L) * realAdjointDiscriminant x := by
  let b := Module.finBasis ℝ L
  let d := Module.finrank ℝ L - LieAlgebra.rank ℝ L
  let p := adjointCharacteristicCoefficient b (LieAlgebra.rank ℝ L)
  have hd : LieAlgebra.rank ℝ L + d = Module.finrank ℝ L :=
    Nat.add_sub_of_le (LieAlgebra.rank_le_finrank (R := ℝ) (L := L))
  have hp : p.IsHomogeneous d := adjointCharacteristicCoefficient_isHomogeneous b hd
  have hv : (fun i => t * b.repr x i) = (b.repr (t • x) : Fin (Module.finrank ℝ L) → ℝ) := by
    ext i
    simp [smul_eq_mul]
  have h := eval_coordinate_mul_of_isHomogeneous hp t (b.repr x)
  rw [hv] at h
  change MvPolynomial.eval (b.repr (t • x)) (adjointCharacteristicCoefficient b _) =
    t ^ d * MvPolynomial.eval (b.repr x) (adjointCharacteristicCoefficient b _) at h
  rw [eval_adjointCharacteristicCoefficient, eval_adjointCharacteristicCoefficient] at h
  simp only [realAdjointDiscriminant, h, abs_mul, abs_pow, d]

theorem inverseSqrtRealAdjointDiscriminant_exp_smul (t : ℝ) (x : L) :
    inverseSqrtRealAdjointDiscriminant (Real.exp t • x) =
      Real.exp (-(Module.finrank ℝ L - LieAlgebra.rank ℝ L : ℕ) * t / 2) *
        inverseSqrtRealAdjointDiscriminant x := by
  let d : ℕ := Module.finrank ℝ L - LieAlgebra.rank ℝ L
  have hs : Real.sqrt (Real.exp ((d : ℝ) * t)) = Real.exp ((d : ℝ) * t / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
    congr 1
    ring
  change (Real.sqrt (realAdjointDiscriminant (Real.exp t • x)))⁻¹ =
    Real.exp (-(d : ℝ) * t / 2) * (Real.sqrt (realAdjointDiscriminant x))⁻¹
  rw [realAdjointDiscriminant_smul, abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul,
    Real.sqrt_mul (Real.exp_nonneg _), hs, mul_inv, ← Real.exp_neg]
  congr 2
  ring

section Topology

variable [TopologicalSpace L] [T2Space L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L]

theorem continuous_realAdjointDiscriminant : Continuous (realAdjointDiscriminant : L → ℝ) := by
  let b := Module.finBasis ℝ L
  let p := adjointCharacteristicCoefficient b (LieAlgebra.rank ℝ L)
  have hb : Continuous b.equivFun := b.equivFun.toLinearMap.continuous_of_finiteDimensional
  have hp : Continuous (fun x : L => MvPolynomial.eval (b.repr x) p) :=
    (MvPolynomial.continuous_eval p).comp hb
  exact hp.abs.congr fun x => congrArg abs (eval_adjointCharacteristicCoefficient b _ x)

theorem measurable_inverseSqrtRealAdjointDiscriminant [MeasurableSpace L] [OpensMeasurableSpace L] :
    Measurable (inverseSqrtRealAdjointDiscriminant : L → ℝ) :=
  (Real.continuous_sqrt.comp continuous_realAdjointDiscriminant).measurable.inv

end Topology

end Langlands.Algebra

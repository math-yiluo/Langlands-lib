import Langlands.Endoscopy.Generic.ExponentialAlgebra
import Mathlib.LinearAlgebra.Semisimple
import Mathlib.FieldTheory.Perfect
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Recovery by difference quotients along positive integral powers -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open NormedSpace HarmonicAnalysis.UnitConjugation Polynomial Filter Metric Set _root_.Topology

namespace ExponentialAlgebra

private theorem separable_mem {K A : Type*} [Field K] [CharZero K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] {x y : A} (hy : y ∈ Algebra.adjoin K {x})
    (hx : IsSeparable K x) : IsSeparable K y := by
  let L := Algebra.lmul K A
  have hL (z : A) : minpoly K (L z) = minpoly K z :=
    minpoly.algHom_eq L Algebra.lmul_injective z
  have hs : (L x).IsSemisimple := by
    apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero _ (minpoly.aeval K (L x))
    rw [hL, ← PerfectField.separable_iff_squarefree]
    exact hx
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
  obtain ⟨p, rfl⟩ := hy
  change IsSeparable K (aeval x p)
  rw [IsSeparable, PerfectField.separable_iff_squarefree, ← hL, ← aeval_algHom_apply]
  exact (hs.aeval p).minpoly_squarefree

-- Compactness argument as in UnitConjugation.ExponentialConjugacy.
variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F] [CharZero F]

omit [CharZero F] in
private theorem exists_pos_nat_norm_lt_one [ProperSpace F] :
    ∃ p : ℕ, p ≠ 0 ∧ ‖(p : F)‖ < 1 := by
  have hball (m : ℕ) : (m : F) ∈ closedBall 0 1 := by
    simpa only [mem_closedBall, dist_zero_right] using IsUltrametricDist.norm_natCast_le_one F m
  obtain ⟨_, _, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : F) 1).tendsto_subseq hball
  obtain ⟨k, hk⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq 1 one_pos
  have hlt := hφ (Nat.lt_succ_self k)
  refine ⟨φ (k + 1) - φ k, (Nat.sub_pos_of_lt hlt).ne', ?_⟩
  rw [Nat.cast_sub hlt.le, ← dist_eq_norm]
  exact hk (k + 1) (Nat.le_succ k) k le_rfl

variable [ProperSpace F] {A : Type*} [NormedRing A] [NormedAlgebra F A]
  [CompleteSpace A] [FiniteDimensional F A]

private theorem recover {x : A} (hx : x ∈ eball 0 (expSeries F A).radius)
    {n : ℕ} (hn : n ≠ 0) : x ∈ Algebra.adjoin F {exp x ^ n} := by
  obtain ⟨p, hp, hpNorm⟩ := exists_pos_nat_norm_lt_one (F := F)
  let u (k : ℕ) : F := (n : F) * (p : F) ^ k
  have hu : Tendsto u atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Eventually.of_forall fun k => ?_⟩
    · simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hpNorm).const_mul (n : F)
    · exact mul_ne_zero (Nat.cast_ne_zero.mpr hn) (pow_ne_zero k (Nat.cast_ne_zero.mpr hp))
  have hd : HasDerivAt (fun t : F => exp (t • x)) x 0 := by
    simpa using hasDerivAt_exp_smul_const_of_mem_ball x (0 : F)
      (by rw [zero_smul]; exact mem_eball_self (exponentialPositiveRadius F A))
  let S := Algebra.adjoin F {exp x ^ n}
  have hS : IsClosed (S : Set A) := S.toSubmodule.closed_of_finiteDimensional
  refine hS.mem_of_tendsto (hd.tendsto_slope.comp hu) (Eventually.of_forall fun k => ?_)
  rw [Function.comp_apply, slope_def_module, zero_smul, exp_zero]
  apply S.smul_mem
  refine S.sub_mem ?_ S.one_mem
  have hux : u k • x = (n * p ^ k) • x := by
    rw [← Nat.cast_smul_eq_nsmul F, Nat.cast_mul, Nat.cast_pow]
  rw [hux, exp_nat_smul_of_mem_eball hx, pow_mul]
  exact pow_mem (Algebra.self_mem_adjoin_singleton _ _) _

end ExponentialAlgebra

universe f a

theorem exponentialAlgebra : ExponentialAlgebraStatement.{f,a} := by
  intro F _ _ _ _ A _ _ _ _ x n hx hn
  have h₁ : exp x ^ n ∈ Algebra.adjoin F {x} := by
    apply pow_mem
    let S := Algebra.adjoin F {x}
    have hS : IsClosed (S : Set A) := S.toSubmodule.closed_of_finiteDimensional
    rw [exp_eq_tsum F]
    exact tsum_mem hS fun i =>
      SMulMemClass.smul_mem _ (pow_mem (Algebra.self_mem_adjoin_singleton F x) i)
  have h₂ := ExponentialAlgebra.recover hx hn
  exact ⟨le_antisymm (Algebra.adjoin_singleton_le h₁) (Algebra.adjoin_singleton_le h₂),
    ExponentialAlgebra.separable_mem h₂, ExponentialAlgebra.separable_mem h₁⟩

end Langlands.Endoscopy.Generic

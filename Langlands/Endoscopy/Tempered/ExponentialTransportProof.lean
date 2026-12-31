import Langlands.Endoscopy.Tempered.ExponentialTransportStatement
import Langlands.HarmonicAnalysis.UnitConjugation.ExponentialChart
import Langlands.Analysis.UltrametricMatrixPower
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Matrix exponential injectivity at unit values and conjugacy of chart points -/

noncomputable section
set_option autoImplicit false
open scoped Topology Matrix.Norms.Elementwise
namespace Langlands.Endoscopy.Tempered
open Filter NormedSpace HarmonicAnalysis.UnitConjugation

universe f m g x

namespace ExponentialTransport

variable (F : Type f) [NontriviallyNormedField F] [CharZero F]
    {A : Type*} [NormedRing A] [NormedAlgebra F A]

private theorem series {z : A} (hz : exp z ≠ 0) :
    Summable (fun n : ℕ => (n.factorial : F)⁻¹ • z ^ n) := by
  by_contra h
  exact hz ((congrFun (exp_eq_tsum F) z).trans (tsum_eq_zero_of_not_summable h))

variable [IsUltrametricDist A]
include F

set_option maxHeartbeats 700000 in
/-- The ordinary Cauchy product works on the entire convergence domain here. -/
private theorem product {z w : A} (hc : Commute z w) (hz : exp z ≠ 0) (hw : exp w ≠ 0) :
    exp (z + w) = exp z * exp w := by
  let : NonarchimedeanRing A :=
    { (inferInstance : IsTopologicalRing A) with
      is_nonarchimedean := NonarchimedeanAddGroup.is_nonarchimedean }
  have hs := series F hz
  have ht := series F hw
  rw [exp_eq_tsum F, hs.tsum_mul_tsum_eq_tsum_sum_antidiagonal ht
    (hs.mul_of_nonarchimedean ht)]
  refine tsum_congr fun n => ?_
  rw [hc.add_pow' n, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ij hij => ?_
  obtain rfl : ij.1 + ij.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  rw [← Nat.cast_smul_eq_nsmul F, smul_smul, Nat.cast_add_choose, smul_mul_smul_comm]
  field_simp [Nat.factorial_ne_zero]

private theorem power [Nontrivial A] {z : A} (hz : IsUnit (exp z)) (n : ℕ) :
    exp (n • z) = exp z ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : exp (n • z) ≠ 0 := ih.symm ▸ (hz.pow n).ne_zero
    rw [succ_nsmul, product F ((Commute.refl z).smul_left n) hn hz.ne_zero, ih, pow_succ]

variable [IsUltrametricDist F] [ProperSpace F]

omit [CharZero F] in
private theorem small_integer : ∃ p : ℕ, p ≠ 0 ∧ ‖(p : F)‖ < 1 := by
  have h (n : ℕ) : (n : F) ∈ Metric.closedBall 0 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using
      IsUltrametricDist.norm_natCast_le_one F n
  obtain ⟨_, _, k, hmono, ht⟩ := (isCompact_closedBall (0 : F) 1).tendsto_subseq h
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp ht.cauchySeq 1 zero_lt_one
  have hlt := hmono (Nat.lt_succ_self N)
  refine ⟨k (N+1) - k N, (Nat.sub_pos_of_lt hlt).ne', ?_⟩
  rw [Nat.cast_sub hlt.le, ← dist_eq_norm]
  exact hN (N+1) (Nat.le_succ N)

variable [CompleteSpace A]

/-- Scalar contraction by natural numbers brings any two logarithms into a
single injectivity neighborhood, without shrinking the original domain. -/
theorem injective : Set.InjOn (exp : A → A) {z | IsUnit (exp z)} := by
  intro z hz w hw h
  nontriviality A
  obtain ⟨e, he, _, _, _, heval⟩ :=
    exponentialChart (F := F) (A := A) Set.univ isOpen_univ (Set.mem_univ 0)
  obtain ⟨p, hp, hsmall⟩ := small_integer F
  have ht := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hsmall
  have hmem (v : A) : ∀ᶠ n : ℕ in atTop, (p : F) ^ n • v ∈ e.source :=
    (ht.zero_smul_const v).eventually_mem (e.open_source.mem_nhds he)
  obtain ⟨n, hz', hw'⟩ := ((hmem z).and (hmem w)).exists
  apply smul_right_injective A (pow_ne_zero n (Nat.cast_ne_zero.mpr hp : (p : F) ≠ 0))
  apply e.injOn hz' hw'
  rw [heval, heval, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul,
    power F hz, power F hw, h]

end ExponentialTransport

section Matrix

variable {F : Type f} [NontriviallyNormedField F] [IsUltrametricDist F]
    {ι : Type m} [Fintype ι] [DecidableEq ι]

attribute [local instance] UltrametricMatrix.isUltrametricDist

private local instance supRing : NormedRing (Matrix ι ι F) :=
  { (Matrix.normedAddCommGroup : NormedAddCommGroup (Matrix ι ι F)),
    (inferInstance : Ring (Matrix ι ι F)) with norm_mul_le := UltrametricMatrix.norm_mul_le }

private local instance supAlgebra : NormedAlgebra F (Matrix ι ι F) :=
  { (inferInstance : Algebra F (Matrix ι ι F)) with norm_smul_le := fun c z => (norm_smul c z).le }

private local instance supComplete [CompleteSpace F] :
    @CompleteSpace (Matrix ι ι F) supRing.toUniformSpace :=
  inferInstanceAs (CompleteSpace (ι → ι → F))

/-- Transporter equations for a faithful matrix exponential chart. -/
theorem exponentialTransport : ExponentialTransportStatement.{f,m,g,x} := by
  intro K _ _ _ _ J _ _
  have hinj := ExponentialTransport.injective K (A := Matrix J J K)
  refine ⟨hinj, ?_⟩
  intro G _ _ X _ _ i ρ e hi hr ha he v hv w hw j
  let C : Matrix J J K ≃ₐ[K] Matrix J J K :=
    MulSemiringAction.toAlgEquiv K _ (ConjAct.toConjAct (ρ.toHomUnits j⁻¹))
  have hC (z : Matrix J J K) : C z = ρ j⁻¹ * z * ρ j := by
    change ρ j⁻¹ * z * ρ (j⁻¹)⁻¹ = _
    rw [inv_inv]
  have hmap : C (exp (i v)) = exp (C (i v)) := by
    have h := map_exp_sub_one C (i v)
    rw [map_sub, map_one, sub_left_inj] at h
    exact h
  rw [← hr.eq_iff, map_mul, map_mul, he v hv, he w hw, ← hC, hmap,
    ← hi.eq_iff, ha, inv_inv, ← hC]
  have hu : IsUnit (exp (i w)) := by
    rw [← he w hw]
    exact (Group.isUnit _).map ρ
  exact ⟨fun h => hinj (show IsUnit (exp (C (i v))) from h.symm ▸ hu) hu h,
    fun h => congrArg exp h⟩

end Matrix
end Langlands.Endoscopy.Tempered

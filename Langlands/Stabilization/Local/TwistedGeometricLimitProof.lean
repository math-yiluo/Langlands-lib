import Langlands.Stabilization.Local.TwistedGeometricLimit
import Langlands.Stabilization.Local.TwistedGeometricProof
import Langlands.Stabilization.Local.TwistedFaceLimitProof

/-! # Summing perturbation errors on a geometric presentation -/

noncomputable section
open Filter Topology Classical
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open TraceFormula.Local Weighted CompactSystem
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe w z

theorem twistedGeometricLimit : TwistedGeometricLimitStatement.{w,z} := by
  intro laws F _ _ _ _ _ M N _ _ G L R h P hp S H g x
  obtain ⟨_, generator_eq, _, _, support, _⟩ := (twistedGeometric P).2 hp S H
  obtain ⟨Ω, hΩ, hz⟩ := support g x
  refine ⟨Ω, hΩ, ?_⟩
  intro u hu K I l t ht
  have value (a : rationalPoints M.G →₀ ℂ) :
      P.compact S g (P.combine a) x = ∑ p ∈ a.support, a p * (R.family h).row S p g x := by
    simp only [PointMeasures.combine, Finsupp.linearCombination_apply, Finsupp.sum,
      map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, generator_eq, smul_eq_mul]
  obtain ⟨_, face⟩ := twistedFaceLimit.{w,z} laws R
  have each (p) (hpK : p ∈ K) := face S H u hu p l (fun i => t i p) (ht p hpK)
  constructor
  · intro a ha
    constructor
    · have he := tendsto_finsetSum a.support fun p hp' =>
        ((each p (ha hp')).1).const_mul ‖a p‖
      simpa only [FaceSystem.totalError, mul_zero, Finset.sum_const_zero] using he
    · rw [value]
      exact tendsto_finsetSum a.support fun p hp' =>
        ((each p (ha hp')).2 g x).1.const_mul (a p)
  choose! c hc hb using fun p hp' => ((each p hp').2 g x).2
  let C := 1 + ∑ p ∈ K, c p
  have hC : 0 < C := add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun p hp' => (hc p hp').le)
  refine ⟨C, hC, ?_⟩
  filter_upwards [(eventually_all_finset K).mpr hb] with i hi
  intro a ha
  have e : ‖P.compact S g (P.combine a) x - R.totalApproximation S u a (t i) g x‖ ≤
      C * R.totalError a (t i) := by
    rw [value, FaceSystem.totalApproximation, ← Finset.sum_sub_distrib, FaceSystem.totalError,
      Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp' => ?_)
    have hm : c p ≤ C :=
      (Finset.single_le_sum (f := c) (fun q hq => (hc q hq).le) (ha hp')).trans
        (le_add_of_nonneg_left zero_le_one)
    have he : 0 ≤ R.error p (t i p) := Finset.sum_nonneg fun _ _ => abs_nonneg _
    rw [← mul_sub, norm_mul, mul_left_comm C]
    exact mul_le_mul_of_nonneg_left ((hi p (ha hp')).trans (mul_le_mul_of_nonneg_right hm he))
      (norm_nonneg _)
  refine ⟨e, fun O hO hd => ?_⟩
  rwa [hz _ O hO hd, zero_sub, norm_neg] at e

end Langlands.Stabilization.Local.Twisted

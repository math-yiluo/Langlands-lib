import Langlands.Endoscopy.GeometricTransfer.ChamberExtrapolation
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-! # Extrapolation under differentiation of reflected values -/

noncomputable section
open Filter Topology ContinuousLinearMap
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.ChamberExtension

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Operator weights retain the moment identities under the chain rule. -/
structure Operators (W : Extrapolation) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] where
  A : W.I → F →L[ℝ] F
  decay : ∀ k : ℕ, Summable fun i => ‖A i‖ * W.b i ^ k
  moment : ∀ k : ℕ, HasSum (fun i => W.b i ^ k • A i)
    (if k = 0 then ContinuousLinearMap.id ℝ F else 0)

namespace Extrapolation
variable (W : Extrapolation)

def operators (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] : Operators W F where
  A i := W.a i • ContinuousLinearMap.id ℝ F
  decay k := by
    simpa only [norm_smul, mul_right_comm _ ‖ContinuousLinearMap.id ℝ F‖] using
      (W.decay k).mul_right ‖ContinuousLinearMap.id ℝ F‖
  moment k := by
    simpa only [mul_smul, ite_smul, one_smul, zero_smul] using
      (W.moment k).smul_const (ContinuousLinearMap.id ℝ F)

/-- For a rank one projection `P` along the inward direction these maps
send negative levels of the wall equation to positive ones. -/
def reflect (P : V →L[ℝ] V) (i : W.I) : V →L[ℝ] V :=
  ContinuousLinearMap.id ℝ V - W.b i • P

theorem reflect_norm (P : V →L[ℝ] V) (i : W.I) :
    ‖W.reflect P i‖ ≤ W.b i * (1 + ‖P‖) := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (zero_lt_one.trans (W.large i)).le, mul_add, mul_one]
  exact add_le_add_left (ContinuousLinearMap.norm_id_le.trans (W.large i).le) _

end Extrapolation

namespace Operators
variable {W : Extrapolation} (D : Operators W F)

theorem summable : Summable (fun i => ‖D.A i‖) := by simpa using D.decay 0

theorem sum_apply (u : F) : HasSum (fun i => D.A i u) u := by
  simpa using (ContinuousLinearMap.apply ℝ F u).hasSum (D.moment 0)

/-- The linear dependence on the outside weight in the chain rule. -/
def chain (P : V →L[ℝ] V) : (F →L[ℝ] F) →L[ℝ] (V →L[ℝ] F) →L[ℝ] (V →L[ℝ] F) :=
  ((compL ℝ (V →L[ℝ] F) (V →L[ℝ] F) (V →L[ℝ] F)).flip ((compL ℝ V V F).flip P)).comp
    (compL ℝ V F F)

theorem chain_apply (P : V →L[ℝ] V) (A : F →L[ℝ] F) (L : V →L[ℝ] F) :
    chain P A L = A.comp (L.comp P) := rfl

theorem chain_id : chain (ContinuousLinearMap.id ℝ V) (ContinuousLinearMap.id ℝ F) =
    ContinuousLinearMap.id ℝ (V →L[ℝ] F) := by ext; rfl

theorem chain_norm (P : V →L[ℝ] V) (A : F →L[ℝ] F) : ‖chain P A‖ ≤ ‖A‖ * ‖P‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro L
  rw [chain_apply, mul_right_comm]
  exact (A.opNorm_comp_le _).trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (L.opNorm_comp_le P) (norm_nonneg _))

private theorem chain_moment (P : V →L[ℝ] V) (k : ℕ) :
    HasSum (fun i => W.b i ^ k • chain (W.reflect P i) (D.A i))
      (if k = 0 then ContinuousLinearMap.id ℝ (V →L[ℝ] F) else 0) := by
  have h₁ := (chain (F := F) (ContinuousLinearMap.id ℝ V)).hasSum (D.moment k)
  have h₂ := (chain (F := F) P).hasSum (D.moment (k + 1))
  have h := h₁.sub h₂
  simp only [Nat.succ_ne_zero, ite_false, map_zero, sub_zero, apply_ite (chain _), chain_id] at h
  refine h.congr_fun fun i => ?_
  ext L x
  simp only [map_smul, _root_.sub_apply, _root_.smul_apply, chain_apply, comp_apply,
    id_apply, Extrapolation.reflect, map_sub, smul_sub, pow_succ, mul_smul]

def derivative (P : V →L[ℝ] V) : Operators W (V →L[ℝ] F) where
  A i := chain (W.reflect P i) (D.A i)
  moment := D.chain_moment P
  decay k := by
    refine Summable.of_nonneg_of_le (fun i => mul_nonneg (norm_nonneg _)
      (pow_nonneg (zero_lt_one.trans (W.large i)).le k)) (fun i => ?_)
      ((D.decay (k + 1)).mul_right (1 + ‖P‖))
    have hi : 0 < W.b i := zero_lt_one.trans (W.large i)
    calc
      _ ≤ ‖D.A i‖ * (W.b i * (1 + ‖P‖)) * W.b i ^ k := by
        gcongr
        exact (chain_norm _ _).trans (mul_le_mul_of_nonneg_left (W.reflect_norm _ _) (norm_nonneg _))
      _ = _ := by rw [pow_succ]; ring

end Operators
end Langlands.Endoscopy.GeometricTransfer.ChamberExtension

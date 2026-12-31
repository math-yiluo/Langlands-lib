import Langlands.Stabilization.Descent.DescentRows

/-! # Proof of the comparison of matching rows at V -/

namespace Langlands.Stabilization.Descent

open Endoscopy.SimultaneousTransfer DescentRows

universe u v

private theorem eval_matching {A B : Tests.{u,v}} {M : Matching A B} {T : A.Q →ₗ[ℂ] B.Q}
    (hT : M.IsTransfer T) (f : A.Test) (x : M.regular) :
    B.eval x.val (T (A.classOf f)) = ∑ t : Classes M x, M.coeff x t.val * A.orbital t.val f := by
  rw [hT, Matching.row, Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, smul_eq_mul]
  exact (Finset.sum_attach _ (fun t => M.coeff x t * A.orbital t f)).symm

theorem descentRows : DescentRowsStatement.{u,v} := by
  intro A C B M N R T T₀ hT hT₀ hd f f₀ c i g laws
  obtain ⟨hc, hi, hg⟩ := laws
  have h₆ (x : N.regular) : B.eval x.val (T (A.classOf f)) =
      ∑ t : Classes N x, R.factor x t * R.integral f x t := by
    refine (eval_matching hT f ⟨x.val, R.same x⟩).trans ?_
    exact ((R.back x).sum_comp (fun s => M.coeff ⟨x.val, R.same x⟩ s.val * A.orbital s.val f)).symm
  have h₈ (x : N.regular) : B.eval x.val (T (A.classOf f)) =
      c * ∑ t : Classes N x, N.coeff x t.val * R.integral f x t := by
    rw [h₆, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by rw [hc, mul_assoc]
  refine ⟨h₆, h₈, hd.eq_of_eval_eq ?_⟩
  intro x
  rw [h₈, map_smul, smul_eq_mul, eval_matching hT₀, Finset.mul_sum, Finset.mul_sum]
  symm
  apply Fintype.sum_equiv (R.ad x)
  intro t
  rw [hi, hg, Equiv.symm_apply_apply]
  ac_rfl

end Langlands.Stabilization.Descent

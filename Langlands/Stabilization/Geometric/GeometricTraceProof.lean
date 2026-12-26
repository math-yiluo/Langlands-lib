import Langlands.Stabilization.Geometric.GeometricTrace
import Langlands.Stabilization.Geometric.ProperExpansionProof

/-! # The formal trace recursion on the stable quotient and the orbital subtraction -/

noncomputable section

open Langlands.Global
open scoped Classical

universe u v w r

namespace Langlands.Stabilization.Geometric

open GeometricRange GeometricTrace

private theorem subtract_orbital {F : Type u} [Field F] [NumberField F]
    {A : CoefficientCase.{u,v,w,r} F} (T : GeometricTrace A) (f : A.T.space) :
    T.difference f = T.proper f - A.D.blockSum (A.C.properSum orbital) f := by
  unfold difference endoscopicDifference residualDifference endoscopic GeometricTrace.residual
    CoefficientFamilies.endoscopicForm CoefficientFamilies.residualForm
  by_cases h : A.G.toMultipleGroup.IsQuasiSplit
  · simp only [h, ite_true, dite_true, LinearMap.sub_apply]
    abel
  · simp only [h, ite_false, dite_false, sub_zero]

theorem geometricTrace : GeometricTraceStatement.{u,v,w,r} := by
  intro F _ _ A T
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_cases h : A.G.toMultipleGroup.IsQuasiSplit
    · simp only [endoscopic, h, ite_true, dite_true, GeometricTrace.residual, add_comm T.proper,
        sub_add_cancel]
    · simp only [endoscopic, h, ite_false, dite_false, add_zero]
  · intro h
    exact ite_eq_left h
  · intro I S he hq
    by_cases h : A.G.toMultipleGroup.IsQuasiSplit
    · refine ⟨(hq h).trans (ite_eq_left h).symm, ?_⟩
      funext k
      rw [dite_eq_left h, hq h] at he
      rw [GeometricTrace.residual, he, add_comm, add_sub_cancel_right]
    · rw [dite_eq_right h, add_zero] at he
      exact ⟨he.trans (ite_eq_right h).symm, funext fun k => (h k).elim⟩
  · intro e g hg
    have hn : (A.C.proper.aux e).basis.stablyNull.mkQ g = 0 := by
      rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
      exact hg
    rw [lowerValue, hn, map_zero]
  · intro f g hg
    let _ := A.C.proper.reps.finite
    let _ := Fintype.ofFinite A.C.proper.reps.Index
    have hp : T.proper f = ∑ᶠ e, ((A.C.proper.aux e).weight : ℂ) * T.lowerValue e (g e) := by
      rw [proper, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, LinearMap.sum_apply]
      apply Finset.sum_congr rfl
      intro e _
      rw [LinearMap.smul_apply, LinearMap.comp_apply, T.onMatch e f _ (hg e), smul_eq_mul]
      rfl
    refine ⟨hp, ?_⟩
    intro hs hm
    rw [subtract_orbital, hp, (properExpansion A.C orbital hs.2.1 hs.2.2).2.2.2 hm f g hg]
    simp only [finsum_eq_sum_of_fintype, mul_sub, Finset.sum_sub_distrib]

end Langlands.Stabilization.Geometric

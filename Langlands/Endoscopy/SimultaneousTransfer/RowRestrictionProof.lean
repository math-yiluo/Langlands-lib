import Langlands.Endoscopy.SimultaneousTransfer.RowRestriction

namespace Langlands.Endoscopy.SimultaneousTransfer

universe u v

namespace Matching

variable {A B : Tests.{u,v}} {m : Matching A B}

/-- A transfer evaluates each class by its matching row, written with the source
evaluations on classes in place of the orbital forms on tests. -/
theorem IsTransfer.eval_apply {T : A.Q →ₗ[ℂ] B.Q} (hT : m.IsTransfer T) (j : m.regular)
    (x : A.Q) :
    B.eval j.val (T x) = Finsupp.linearCombination ℂ A.eval (m.coeff j) x := by
  obtain ⟨f, rfl⟩ := A.kernel.mkQ_surjective x
  change B.eval j.val (T (A.classOf f)) = _
  rw [hT f j, row, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
    Finsupp.sum, Finsupp.sum, LinearMap.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply]
  rfl

end Matching

/-- Mœglin–Waldspurger I.4.11 (1)–(4), regular orbital criterion: restricted
rows give `r ∘ T = S ∘ c`, and empty restricted rows give `r ∘ T = 0`. -/
theorem rowRestriction : RowRestrictionStatement.{u,v} := by
  refine ⟨?_, ?_⟩
  · intro A B C E m n c r ⟨s, hsep, hrow⟩ T S hT hS
    apply LinearMap.ext
    intro x
    apply hsep
    intro k hk
    obtain ⟨j, b, w, hr, hw, hn⟩ := hrow k hk
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hr, hT.eval_apply, hS.eval_apply, hn,
      map_smul, LinearMap.smul_apply, smul_eq_mul, Finsupp.linearCombination_linearCombination]
    congr 1
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum,
      Finsupp.sum, LinearMap.sum_apply, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [LinearMap.smul_apply, LinearMap.smul_apply, hw i hi x]
  · intro A B E m r ⟨s, hsep, hrow⟩ T hT
    apply LinearMap.ext
    intro x
    rw [LinearMap.zero_apply]
    apply hsep
    intro k hk
    obtain ⟨j, b, hr, hm⟩ := hrow k hk
    rw [LinearMap.comp_apply, hr, hT.eval_apply, hm, map_zero, LinearMap.zero_apply, mul_zero]

end Langlands.Endoscopy.SimultaneousTransfer

import Langlands.Stabilization.Local.Weighted.IrrelevantDescentStatement
import Langlands.Stabilization.Local.Weighted.IrrelevantCancellationProof

/-! # Induction and coset cancellation in irrelevant descent

This module proves `IrrelevantDescentLaws`, the summation and dimension
induction of Mœglin–Waldspurger, vol. 1, II.1.14(iii), (7)–(10): by strong
induction on the dimension `k`, each `I k` lies in the kernel of
`endoscopicWeighted E m S`. On a generator in `B k` the stable descent identity
splits the endoscopic sum into coset sums, and each coset sum vanishes by
`IrrelevantCoset.sum_eq_zero`.
-/

namespace Langlands.Stabilization.Local.Weighted

/-- Vanishing on the distributions induced from irrelevant Levi subgroups,
MW II.1.14(iii). -/
theorem irrelevantDescentLaws : IrrelevantDescentLaws := by
  intro T _ W _ _ M G E m S I B hI hB
  apply iSup_le
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    refine (hI k).trans (sup_le (iSup_le fun r => iSup_le fun hr => ih r hr) ?_)
    refine Submodule.span_le.mpr ?_
    intro x hx
    obtain ⟨Λ, _, c, X, hd, hc⟩ := hB k x hx
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    simp only [endoscopicWeighted, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, hd]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ => ?_
    obtain ⟨D, _, Z, _, _, e, he⟩ := hc l
    rw [← Equiv.sum_comp e (fun t => c l t • X l t), Fintype.sum_sigma]
    refine Finset.sum_eq_zero fun i _ => ?_
    obtain ⟨hc', h⟩ := he i
    simp only [hc', ← Finset.smul_sum]
    rcases h with h | h | h
    · rw [h, zero_smul]
    · simp only [h, Finset.sum_const_zero, smul_zero]
    · rw [h.sum_eq_zero, smul_zero]

end Langlands.Stabilization.Local.Weighted

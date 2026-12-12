import Langlands.Algebra.FiniteSimpleQuotientNilpotenceStatement

/-! # Proof of finite simple quotient tests for nilpotence -/

namespace Langlands

theorem finiteSimpleQuotientNilpotence (R : Type*) (M : Type*)
    [Ring R] [AddCommGroup M] [Module R M] [IsArtinian R M] [IsNoetherian R M] :
    FiniteSimpleQuotientNilpotenceStatement R M := by
  obtain ⟨s, hs⟩ := Finset.exists_inf_le (Subtype.val (p := fun q : Submodule R M => IsCoatom q))
  refine ⟨s, fun f hf => ?_⟩
  have hrange (q : {q : Submodule R M // IsCoatom q}) : LinearMap.range f ≤ q.val :=
    (Finset.le_inf hf).trans (hs q)
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp f.eventually_codisjoint_ker_pow_range_pow
  have hpow : LinearMap.range (f ^ (n + 1)) ≤ LinearMap.range f := by
    rintro _ ⟨y, rfl⟩
    rw [pow_succ', Module.End.mul_apply]
    exact LinearMap.mem_range_self f ((f ^ n) y)
  refine ⟨n + 1, LinearMap.ker_eq_top.mp ?_⟩
  rcases eq_top_or_exists_le_coatom (LinearMap.ker (f ^ (n + 1))) with h | ⟨q, hq, hk⟩
  · exact h
  · have htop := codisjoint_iff.mp (hn (n + 1) (Nat.le_succ n))
    have hle : ⊤ ≤ q := by
      rw [← htop]
      exact sup_le hk (hpow.trans (hrange ⟨q, hq⟩))
    exact (hq.ne_top (top_le_iff.mp hle)).elim

end Langlands

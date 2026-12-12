import Langlands.Algebra.FaithfulModuleSpecializationStatement

/-! # Proof of nilpotence after specialization -/

namespace Langlands

theorem faithfulModuleSpecialization
    (C : Type*) (A : Type*) (J : Type*) (V : Type*)
    [CommRing C] [Ring A] [Algebra C A]
    [AddCommGroup J] [Module C J] [Module.Finite C J]
    [AddCommGroup V] [Module C V] :
    FaithfulModuleSpecializationStatement C A J V := by
  intro j hj x I hI a n hr
  obtain ⟨p, hp, -, hcoeff, hz⟩ :=
    LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero C (j a ^ n) I hr
  have ha : Polynomial.aeval (a ^ n) p = 0 := by
    apply hj
    rw [← Polynomial.aeval_algHom_apply, map_pow, hz, map_zero]
  have hx := congrArg x ha
  rw [← Polynomial.aeval_algHom_apply, map_pow, map_zero, Polynomial.aeval_eq_sum_range,
    Finset.sum_range_succ, hp.coeff_natDegree, one_smul] at hx
  have hsum : ∑ k ∈ Finset.range p.natDegree, p.coeff k • (x a ^ n) ^ k = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hmem : p.coeff k ∈ I :=
      I.pow_le_self (Nat.ne_of_gt (Nat.sub_pos_of_lt (Finset.mem_range.mp hk))) (hcoeff k)
    ext v
    exact hI _ hmem _
  rw [hsum, zero_add, ← pow_mul] at hx
  exact ⟨_, hx⟩

end Langlands

import Langlands.Endoscopy.CoTempered.HNTNegative

/-! # Proof of the one-step negative comparison -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open MixedEndpoint
open scoped Classical
universe u v w t j i o r

private theorem order_le_of_next_zero {U : Type j} (D : Module.End ℕ (U →₀ ℕ))
    (z : U →₀ ℕ) {k m : ℕ} (hk : (D ^ k) z ≠ 0) (hm : (D ^ (m+1)) z = 0) : k ≤ m := by
  by_contra! h
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show m + 1 ≤ k by omega)
  apply hk
  rw [add_comm, pow_add, Module.End.mul_apply, hm, map_zero]

/-- Compare the two orders, and identify the shortened constituent by the
support of the undivided full derivative. -/
theorem hntNegative : HNTNegativeStatement.{u,v,w,t,j,i,o,r} := by
  intro p hp F T ρ x W X b allowed N A H exchange bound limit top
  refine ⟨⟨fun a σ => H.rel a (A.symm (X.code σ)), ?_⟩, fun _ _ => Iff.rfl⟩
  intro a σ ha y d hd h2 hy k a' hh
  let z := A.symm (X.code σ)
  have e := exchange d hd h2
  obtain ⟨z', hz', hcoeff⟩ := H.extract a z ha y d hd h2 hy k a' hh
  have hv : X.power b d σ k (A z') ≠ 0 := by
    have h := e.power k (atom z)
    unfold atom z at h
    rw [ECR.aubertAction_single, Equiv.apply_symm_apply] at h
    unfold JacquetSpectrum.power
    rwa [← h, ECR.aubertAction_apply]
  have hn : X.power b d σ k ≠ 0 := fun h => hv (by rw [h]; rfl)
  have hk : X.power b d σ (k+1) = 0 := by
    have h := (e.power_zero_iff (k+1) z).mp (bound a z ha y d hd h2 hy k a' hh)
    unfold z at h
    rw [Equiv.apply_symm_apply] at h
    exact h
  let m := (X.param σ).count (b,d)
  have hle : k ≤ m := order_le_of_next_zero (X.jac b d) (atom (X.code σ)) hn (limit σ d hd h2)
  refine ⟨hle, fun hm => ?_⟩
  obtain ⟨Q⟩ := top σ d hd h2 hm
  have heq : X.system.deriv b d σ ≠ none ↔ k = m := by
    rw [ne_eq, Q.none_iff]
    exact ⟨fun h => le_antisymm hle (order_le_of_next_zero (X.jac b d) (atom (X.code σ)) h hk),
      fun h => by rw [h] at hn; exact hn⟩
  refine ⟨heq, ?_⟩
  intro σ' hσ'
  have hkm := heq.mp (by simp [hσ'])
  have hs := (X.single_eq_some_iff b d σ m σ').mp hσ'
  rw [hkm, hs] at hv
  have he : X.code σ' = A z' := by
    by_contra h
    exact hv (Finsupp.single_eq_of_ne (Ne.symm h))
  rw [he, Equiv.symm_apply_apply]
  exact hz'

end Langlands.Endoscopy.CoTempered

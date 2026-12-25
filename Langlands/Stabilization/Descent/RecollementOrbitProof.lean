import Langlands.Stabilization.Descent.RecollementOrbit

/-! # From the support identity to cancellation of the global sum -/

namespace Langlands.Stabilization.Descent

/-- The sum of the transported distributions vanishes by testing on the
common stable neighborhood of the support. -/
theorem RecollementOrbit.transport_sum {Z : Type*} [Fintype Z] (o : RecollementOrbit Z)
    (hc : o.Cancels) : ∑ z, o.transport z = 0 := by
  obtain ⟨U, hU, hs, hsum⟩ := hc
  apply LinearMap.ext
  intro φ
  rw [LinearMap.sum_apply]
  change (∑ z, o.distribution (o.change z φ)) = 0
  rw [← map_sum]
  apply o.support _ U hU hs
  intro x hx
  rw [map_sum, Finset.sum_apply]
  simp only [o.action, ← Finset.sum_mul, hsum x hx, zero_mul]

private theorem sum_over_translates {B : Type*} [CommGroup B] (Z : Subgroup B) [Fintype Z]
    (t : B → ℂ) (ht : Function.HasFiniteSupport t)
    (hz : ∀ s, t s ≠ 0 → ∑ z : Z, t (z.val * s) = 0) :
    (∀ s, ∑ z : Z, t (z.val * s) = 0) ∧ (∑ᶠ s, t s) = 0 := by
  have hall (s : B) : ∑ z : Z, t (z.val * s) = 0 := by
    by_cases h : ∃ a : Z, t (a.val * s) ≠ 0
    · obtain ⟨a, ha⟩ := h
      rw [← Equiv.sum_comp (Equiv.mulRight a) (fun z : Z => t (z.val * s))]
      simpa only [Equiv.coe_mulRight, Subgroup.coe_mul, mul_assoc] using hz _ ha
    · exact Finset.sum_eq_zero fun z _ => Classical.byContradiction fun hn => h ⟨z, hn⟩
  refine ⟨hall, ?_⟩
  have hfin (z : Z) : Function.HasFiniteSupport (fun s => t (z.val * s)) :=
    Set.Finite.preimage (Equiv.mulLeft z.val).injective.injOn ht
  have hcard : (Fintype.card Z : ℂ) * (∑ᶠ s, t s) = 0 := calc
    _ = ∑ _ : Z, ∑ᶠ s, t s := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ∑ z : Z, ∑ᶠ s, t (z.val * s) := by
      exact Finset.sum_congr rfl fun z _ => (finsum_comp_equiv (Equiv.mulLeft z.val) (f := t)).symm
    _ = ∑ᶠ s, ∑ z : Z, t (z.val * s) :=
      sum_finsum_comm _ (fun z : Z => fun s => t (z.val * s)) (fun z _ => hfin z)
    _ = 0 := finsum_eq_zero_of_forall_eq_zero hall
  exact (mul_eq_zero.mp hcard).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

universe u v w b

/-- Cancellation of the orbit sums and the sum of MW VI.6.10 (14). -/
theorem recollementOrbit : RecollementOrbitStatement.{u, v, w, b} := by
  refine ⟨fun o hc => o.transport_sum hc, ?_⟩
  intro B _ Z _ V _ weight orbital term hfin hcompare
  apply sum_over_translates Z term hfin
  intro s hs
  obtain ⟨hw, o, S, A, h, hc, hA⟩ := hcompare s hs
  let D : Z → S := fun z => ⟨o.transport z, h z⟩
  have hD : ∑ z, D z = 0 := by
    apply S.subtype_injective
    rw [map_sum, map_zero]
    exact o.transport_sum hc
  calc
    _ = ∑ z : Z, weight s * A (D z) := by
      apply Finset.sum_congr rfl
      intro z _
      dsimp only [term, D]
      rw [hw, hA]
    _ = 0 := by rw [← Finset.mul_sum, ← map_sum, hD, map_zero, mul_zero]

end Langlands.Stabilization.Descent

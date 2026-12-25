import Langlands.Endoscopy.CoTempered.StarDerivativeBound

/-! # Bounding the whole packet by induction from a reduced label -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Packet ECR ECR.DerivativeRank Finsupp
open scoped Classical
universe u i b o

private theorem starPositive {U : Type u} (T : Module.End ℕ (U →₀ ℕ)) : Monotone T := by
  intro v w h
  obtain ⟨z,rfl⟩ := exists_add_of_le h
  rw [map_add]
  exact fun a => Nat.le_add_right _ _

theorem starDerivativeBound : StarDerivativeBoundStatement.{u,i,b,o} := by
  intro U I B _ L s F G k h hl hv
  have hz : ∀ j, (F^(k+1)) (single (s (L.label j)) 1) = 0 := by
    have hn : (((k+1).factorial : ℂ)⁻¹) ≠ 0 :=
      inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    rw [divided, LinearMap.smul_apply, smul_eq_zero, or_iff_right hn, packet, map_sum] at hv
    intro j
    ext q
    have hvq := congrArg (fun v : U →₀ ℂ => v q) hv
    simp only [finsetSum_apply, power_single, toComplex, mapRange_apply, Finsupp.zero_apply,
      ← Nat.cast_sum, Nat.cast_eq_zero] at hvq
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hvq j (Finset.mem_univ _)
  refine ⟨hz, fun q => ?_⟩
  let p := fun j => s (L.label j)
  let T := Finset.univ.filter fun j => (F^k) (single (p j) 1) q ≠ 0
  have lift : ∀ j ∈ T, F (single q 1) = 0 ∧ single (p j) 1 ≤ (G^k) (single q 1) := by
    intro j hj
    have hn := (Finset.mem_filter.mp hj).2
    obtain ⟨r, hr, _, hp⟩ := h.extract k (p j) (hz j) (fun e => hn (by rw [e, Finsupp.zero_apply]))
    have he : r = q := by
      by_contra ne
      have hu := starPositive (F^k) hp q
      rw [h.factorial _ hr, Finsupp.smul_apply, single_eq_of_ne (Ne.symm ne), smul_zero] at hu
      exact hn (Nat.eq_zero_of_le_zero hu)
    exact he ▸ And.intro hr hp
  change ∑ j, (F^k) (single (p j) 1) q ≤ _
  rw [← Finset.sum_filter_of_ne (p := fun j => (F^k) (single (p j) 1) q ≠ 0) (fun _ _ h => h)]
  change ∑ j ∈ T, (F^k) (single (p j) 1) q ≤ _
  obtain hT | ⟨j,hj⟩ := T.eq_empty_or_nonempty
  · simp [hT]
  have hi : Function.Injective p := s.injective.comp hl
  have hle : ∑ i ∈ T, single (p i) 1 ≤ (G^k) (single q 1) := by
    intro a
    rw [finsetSum_apply]
    by_cases ha : ∃ i ∈ T, p i = a
    · obtain ⟨i,hiT,rfl⟩ := ha
      rw [Finset.sum_eq_single_of_mem i hiT (fun r _ hri => single_eq_of_ne (hi.ne hri.symm))]
      exact (lift i hiT).2 _
    · push Not at ha
      rw [Finset.sum_eq_zero fun r hr => single_eq_of_ne (ha r hr).symm]
      exact Nat.zero_le _
  have hle' := starPositive (F^k) hle q
  rw [map_sum, finsetSum_apply, h.factorial _ (lift j hj).1, Finsupp.smul_apply, single_eq_same,
    smul_eq_mul, mul_one] at hle'
  exact hle'

end Langlands.Endoscopy.CoTempered

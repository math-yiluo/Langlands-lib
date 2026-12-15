import Langlands.Endoscopy.Weighted.RegularSplitCartan

namespace Langlands.Endoscopy.Weighted

/-- A family of nonzero linear forms of size less than the field order
is simultaneously nonzero somewhere. -/
theorem finiteFieldAvoidance : FiniteFieldAvoidanceStatement := by
  classical
  intro k _ _ V _ _ _ I _ f hf hcard
  let := Fintype.ofFinite I
  suffices h : ∀ s : Finset I, ∃ v : V, ∀ j ∈ s, f j v ≠ 0 by
    simpa using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨x, hx⟩ := ih
    have hy' : ∃ y, f i y ≠ 0 := by
      by_contra! h
      exact hf i (LinearMap.ext h)
    obtain ⟨y, hy⟩ := hy'
    -- Each form nonzero on x rules out just one parameter on y + t • x.
    let bad : I → k := fun j => -f j y / f j x
    have hbad : ¬ Function.Surjective bad := fun h =>
      hcard.not_ge (Nat.card_le_card_of_surjective bad h)
    obtain ⟨t, ht⟩ := not_forall.mp hbad
    refine ⟨y + t • x, ?_⟩
    intro j hj
    rw [map_add, map_smul, smul_eq_mul]
    by_cases hzero : f j x = 0
    · have hji := (Finset.mem_insert.mp hj).resolve_right (fun h => hx j h hzero)
      rw [hzero, mul_zero, add_zero, hji]
      exact hy
    · intro h
      exact ht ⟨j, (div_eq_iff hzero).mpr (neg_eq_of_add_eq_zero_right h)⟩

end Langlands.Endoscopy.Weighted

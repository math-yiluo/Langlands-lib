import Langlands.Stabilization.Local.Weighted.EndoscopicIndexStatement

/-! # The center index as a kernel order -/

namespace Langlands.Stabilization.Local.Weighted

universe u

variable {T : Type*} [CommGroup T] (M M' G G' : Subgroup T)

/-- Under $(M ⊓ M') ⊔ G' = M'$, the map of II.1.12(1) is surjective. -/
theorem centerQuotientMap_surjective (hs : (M ⊓ M') ⊔ G' = M') :
    Function.Surjective (centerQuotientMap M M' G G') := by
  intro z
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ z
  obtain ⟨y, hy, w, hw, he⟩ := Subgroup.mem_sup.mp
    (show x.val ∈ (M ⊓ M') ⊔ G' from hs.symm ▸ x.property)
  refine ⟨QuotientGroup.mk' _ ⟨y, hy⟩, ?_⟩
  change QuotientGroup.mk' (G'.subgroupOf M') ⟨y, hy.2⟩ = QuotientGroup.mk' _ x
  apply QuotientGroup.eq.mpr
  change y⁻¹ * x.val ∈ G'
  rw [← he, inv_mul_cancel_left]
  exact hw

/-- The kernel of the map of II.1.12(1) has order $[A ⊓ G' : B]$ for $A = M ⊓ M'$, $B = G ⊓ G'$. -/
theorem centerQuotientMap_kernel :
    Nat.card (centerQuotientMap M M' G G').ker =
      (G ⊓ G' : Subgroup T).relIndex ((M ⊓ M') ⊓ G') := by
  erw [centerQuotientMap, QuotientGroup.ker_map, ← Subgroup.relIndex_ker,
    QuotientGroup.ker_mk']
  change ((G ⊓ G' : Subgroup T).comap (M ⊓ M' : Subgroup T).subtype).relIndex
    (G'.subgroupOf (M ⊓ M')) = _
  rw [Subgroup.relIndex_comap, Subgroup.subgroupOf_map_subtype, inf_comm G']

/-- MW II.1.12(2): the ambient index is the kernel order times the Levi index. -/
theorem centerIndex_mul (hGM : G ≤ M) (hGM' : G' ≤ M') (hs : (M ⊓ M') ⊔ G' = M') :
    centerIndex G G' = Nat.card (centerQuotientMap M M' G G').ker * centerIndex M M' := by
  have h := Subgroup.relIndex_inf_mul_relIndex (G ⊓ G') (M ⊓ M') G'
  have hi := Subgroup.relIndex_sup_left G' (M ⊓ M')
  rw [hs, Subgroup.inf_relIndex_right] at hi
  rw [inf_of_le_left (inf_le_inf hGM hGM'), Subgroup.inf_relIndex_right G G', ← hi] at h
  rw [centerQuotientMap_kernel]
  exact h.symm

/-- Proof of `EndoscopicIndexLaws`. -/
theorem endoscopicIndexLaws : EndoscopicIndexLaws.{u} := by
  refine ⟨by simp [endoscopicFactor], by simp [endoscopicFactor], ?_, ?_⟩
  · intro m l g hl ellL ellG hell
    by_cases he : ellG
    · simp only [endoscopicFactor, ite_eq_left he, ite_eq_left (hell he)]
      exact (div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr hl)).symm
    · simp [endoscopicFactor, he]
  · intro T _ M M' G G' hGM hGM' hs φ
    have hm := centerIndex_mul M M' G G' hGM hGM' hs
    refine ⟨centerQuotientMap_surjective M M' G G' hs, centerQuotientMap_kernel M M' G G',
      hm, ?_⟩
    intro hne
    rw [hm] at hne
    have hl : (centerIndex M M' : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (right_ne_zero_of_mul hne)
    rw [endoscopicFactor, ite_eq_left trivial, hm, Nat.cast_mul, mul_comm]
    simpa only [mul_one] using
      (mul_div_mul_left (1 : ℂ) (Nat.card φ.ker : ℂ) hl).trans (one_div _)

end Langlands.Stabilization.Local.Weighted

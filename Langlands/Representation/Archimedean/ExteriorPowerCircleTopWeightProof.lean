import Langlands.Representation.Archimedean.ExteriorPowerCircleTopWeightStatement
import Mathlib.Data.Finset.Powerset

open scoped BigOperators

set_option autoImplicit false

namespace Langlands.Archimedean

universe u v

/-- Count the exterior basis vectors of the top circle weight by deleting
the mandatory positive indices. -/
theorem exteriorPowerCircleTopWeight : ExteriorPowerCircleTopWeightStatement.{u, v} := by
  classical
  intro ι _ _ V _ _ α b w hb q
  let p := positiveWeightIndices w
  let z := Finset.univ.filter fun i => w i = 0
  let μ := ∑ i ∈ p, w i
  have hp (i : ι) : i ∈ p ↔ 0 < w i := by simp [p, positiveWeightIndices]
  have hz (i : ι) : i ∈ z ↔ w i = 0 := by simp [z]
  have hbound (s : Finset ι) : (∑ i ∈ s, w i) ≤ μ := by
    have h₁ : ∑ i ∈ s, w i ≤ ∑ i ∈ s ∩ p, w i := by
      rw [← Finset.sum_sdiff (Finset.inter_subset_left : s ∩ p ⊆ s)]
      apply add_le_of_nonpos_left
      refine Finset.sum_nonpos fun i hi => le_of_not_gt fun h => ?_
      exact (Finset.mem_sdiff.mp hi).2
        (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hi).1, (hp i).mpr h⟩)
    exact h₁.trans (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      fun i hi _ => ((hp i).mp hi).le)
  have hweight (s : Finset ι) :
      (∑ i ∈ s, w i) = μ ↔ p ⊆ s ∧ s ⊆ p ∪ z := by
    constructor
    · intro he
      constructor
      · intro i hi
        by_contra hs
        have hwi := (hp i).mp hi
        have hs' := hbound (insert i s)
        rw [Finset.sum_insert hs] at hs'
        omega
      · intro i hi
        by_contra hh
        have hwi : w i < 0 := by
          have hn : ¬ 0 < w i := fun hpos =>
            hh (Finset.mem_union.mpr (Or.inl ((hp i).mpr hpos)))
          have hne : w i ≠ 0 := fun hzero =>
            hh (Finset.mem_union.mpr (Or.inr ((hz i).mpr hzero)))
          omega
        have he' := Finset.sum_erase_add s w hi
        have hs := hbound (s.erase i)
        omega
    · rintro ⟨hps, hsz⟩
      have hzero : (∑ i ∈ s \ p, w i) = 0 := by
        refine Finset.sum_eq_zero fun i hi => (hz i).mp ?_
        exact (Finset.mem_union.mp (hsz (Finset.mem_sdiff.mp hi).1)).resolve_left
          (Finset.mem_sdiff.mp hi).2
      rw [← Finset.sum_sdiff hps, hzero, zero_add]
  let S := {s : Set.powersetCard ι q | p ⊆ s.val ∧ s.val ⊆ p ∪ z}
  have hspan :
      circleWeightSpace (fun t => exteriorPower.map q (α t)) μ =
        Submodule.span ℂ (b.exteriorPower q '' S) := by
    rw [circleWeightSpace_eq_span_basis (b.exteriorPower q)
      (fun s => ∑ i ∈ s.val, w i) (exteriorPower_basis_mem_circleWeightSpace b w hb)]
    congr 2
    ext s
    exact hweight s.val
  refine ⟨hspan, ?_⟩
  change Module.finrank ℂ (circleWeightSpace (fun t => exteriorPower.map q (α t)) μ) =
    if p.card ≤ q then z.card.choose (q - p.card) else 0
  have hrange : b.exteriorPower q '' S = Set.range (fun s : S => b.exteriorPower q s.val) := by
    ext x
    exact ⟨fun ⟨s, hs, hx⟩ => ⟨⟨s, hs⟩, hx⟩, fun ⟨s, hx⟩ => ⟨s.val, s.property, hx⟩⟩
  have hlin : LinearIndependent ℂ (fun s : S => b.exteriorPower q s.val) :=
    (b.exteriorPower q).linearIndependent.comp _ Subtype.val_injective
  rw [hspan, hrange, finrank_span_eq_card hlin]
  split_ifs with hq
  · have hpz : Disjoint p z := Finset.disjoint_left.mpr fun i hi hj => by
      exact ((hp i).mp hi).ne' ((hz i).mp hj)
    let e : S ≃ z.powersetCard (q - p.card) :=
      { toFun := fun s => ⟨s.val.val \ p, Finset.mem_powersetCard.mpr
          ⟨fun i hi => (Finset.mem_union.mp (s.property.2 (Finset.mem_sdiff.mp hi).1)).resolve_left
            (Finset.mem_sdiff.mp hi).2,
            (Finset.card_sdiff_of_subset s.property.1).trans
              (congrArg (fun k : ℕ => k - p.card) s.val.property)⟩⟩
        invFun := fun t =>
          have ht := Finset.mem_powersetCard.mp t.property
          have hpt := hpz.mono_right ht.1
          ⟨⟨p ∪ t.val, (Finset.card_union_of_disjoint hpt).trans (by omega)⟩,
            Finset.subset_union_left, Finset.union_subset_union_right ht.1⟩
        left_inv := fun s => Subtype.ext (Subtype.ext (Finset.union_sdiff_of_subset s.property.1))
        right_inv := fun t => Subtype.ext
          (Finset.union_sdiff_cancel_left (hpz.mono_right (Finset.mem_powersetCard.mp t.property).1)) }
    rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard]
  · have : IsEmpty S := ⟨fun s => hq ((Finset.card_mono s.property.1).trans_eq s.val.property)⟩
    exact Fintype.card_of_isEmpty

end Langlands.Archimedean

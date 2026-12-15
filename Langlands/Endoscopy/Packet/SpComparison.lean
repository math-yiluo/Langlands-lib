import Langlands.Endoscopy.Packet.Comparison

/-! # The symplectic presentation of the packet quotient -/

open scoped Classical

namespace Langlands.Endoscopy.Packet

/-- When `z` has determinant one, `spMap` gives the comparison equivalence. -/
theorem spComparison : SpComparisonStatement := by
  intro ι _ F hz
  have hrel : F.relations ≤ LinearMap.ker F.det := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, j, hij, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_add]
    simp [GoodFamily.det, dimParity, e, F.dim_eq hij, CharTwo.add_self_eq_zero]
  refine ⟨LinearEquiv.ofBijective F.spMap ⟨?_, ?_⟩, fun _ => rfl⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro q
    refine Submodule.Quotient.induction_on _ q ?_
    intro x hx
    change (Submodule.Quotient.mk x.val : F.Full) = 0 at hx
    rw [Submodule.Quotient.mk_eq_zero, GoodFamily.centralRelations] at hx
    obtain ⟨r, hr, v, hv, he⟩ := Submodule.mem_sup.mp hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv
    have hdet : F.det x.val = 0 := x.property
    rw [← he, map_add, LinearMap.mem_ker.mp (hrel hr), map_smul, hz, smul_eq_mul,
      mul_one, zero_add] at hdet
    rw [hdet, zero_smul, add_zero] at he
    rw [Submodule.Quotient.mk_eq_zero]
    change x.val ∈ F.relations
    exact he ▸ hr
  · intro q
    refine Submodule.Quotient.induction_on _ q ?_
    intro x
    have hx : x + F.det x • z ι ∈ F.plus := by
      rw [GoodFamily.plus, LinearMap.mem_ker, map_add, map_smul, hz, smul_eq_mul, mul_one,
        CharTwo.add_self_eq_zero]
    refine ⟨Submodule.Quotient.mk (⟨_, hx⟩ : F.plus), ?_⟩
    change (Submodule.Quotient.mk (x + F.det x • z ι) : F.Full) = Submodule.Quotient.mk x
    rw [Submodule.Quotient.eq, add_sub_cancel_left]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨F.det x, rfl⟩)

end Langlands.Endoscopy.Packet

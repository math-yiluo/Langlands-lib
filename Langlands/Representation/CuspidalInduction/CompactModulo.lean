import Langlands.Representation.CuspidalInduction.Statement

/-! Compact bounds with explicit representatives, and their consequences
for quotients. Only the finite index argument uses a central subgroup. -/
noncomputable section
namespace CuspidalInduction.Cover
open scoped Pointwise
variable {E : Type*} [Group E] [TopologicalSpace E]

def CompactModulo (M : Subgroup E) (S : Set E) : Prop :=
  ∃ C : Set E, IsCompact C ∧ S ⊆ C * (M : Set E)

namespace CompactModulo
variable {M N H : Subgroup E} {S : Set E}

theorem mono (h : CompactModulo M S) {T : Set E} (le : T ⊆ S) : CompactModulo M T := by
  obtain ⟨C,hc,b⟩ := h
  exact ⟨C,hc,le.trans b⟩

variable [IsTopologicalGroup E]

theorem trans (h : CompactModulo M S) (b : CompactModulo N (M : Set E)) :
    CompactModulo N S := by
  obtain ⟨C,hc,f⟩ := h
  obtain ⟨D,hd,g⟩ := b
  refine ⟨C * D,hc.mul hd,fun e he => ?_⟩
  obtain ⟨a,ha,z,hz,rfl⟩ := f he
  obtain ⟨c,hc',w,hw,rfl⟩ := g hz
  exact ⟨_,Set.mul_mem_mul ha hc',_,hw,mul_assoc a c w⟩

omit [IsTopologicalGroup E] in
theorem quotient (h : CompactModulo M (H : Set E)) (le : M ≤ H)
    (closed : IsClosed (H : Set E)) : CompactSpace (H ⧸ M.subgroupOf H) := by
  obtain ⟨C,hc,bd⟩ := h
  let p : H → H ⧸ M.subgroupOf H := QuotientGroup.mk
  have cp : IsCompact ((Subtype.val : H → E) ⁻¹' C) :=
    closed.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage hc
  have all : p '' ((Subtype.val : H → E) ⁻¹' C) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro t
    let g := t.out
    obtain ⟨a,ha,z,hz,eq⟩ := bd g.property
    have ah : a ∈ H := by
      have hh := H.mul_mem g.property (H.inv_mem (le hz))
      rwa [← eq,mul_inv_cancel_right] at hh
    refine ⟨⟨a,ah⟩,ha,Eq.trans ?_ (Quotient.out_eq t)⟩
    apply QuotientGroup.eq.mpr
    change a⁻¹ * g.val ∈ M
    rwa [← eq,inv_mul_cancel_left]
  have c := cp.image (show Continuous p from QuotientGroup.continuous_mk)
  rw [all] at c
  exact ⟨c⟩

theorem of_finite_index {K : Subgroup E} (cp : IsCompact (K : Set E))
    (idx : ((K ⊔ Subgroup.center E).comap H.subtype).FiniteIndex) :
    CompactModulo (Subgroup.center E) (H : Set E) := by
  let B := (K ⊔ Subgroup.center E).comap H.subtype
  let _ : B.FiniteIndex := idx
  let T := Set.range (fun a : H ⧸ B => a.out.val)
  refine ⟨T * K,(Set.finite_range _).isCompact.mul cp,fun e he => ?_⟩
  let g : H := ⟨e,he⟩
  let a : H ⧸ B := QuotientGroup.mk g
  have ha : a.out⁻¹ * g ∈ B := QuotientGroup.eq.mp (Quotient.out_eq a)
  obtain ⟨k,hk,z,hz,eq⟩ := Subgroup.mem_sup_of_normal_right.mp ha
  change k * z = a.out.val⁻¹ * e at eq
  exact ⟨a.out.val * k,Set.mul_mem_mul (show a.out.val ∈ T from ⟨a,rfl⟩) hk,
    z,hz,by change a.out.val * k * z = e; rw [mul_assoc,eq,mul_inv_cancel_left]⟩

end CompactModulo
end CuspidalInduction.Cover

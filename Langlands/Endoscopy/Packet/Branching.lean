import Langlands.Endoscopy.Packet.DerivativeFourier

/-! # Branching by restriction of packet characters -/

noncomputable section
namespace Langlands.Endoscopy.Packet.PairedPacket
open scoped Classical
variable {M G B C : Type*} [AddCommGroup B] [AddCommGroup C]
    (L : PairedPacket M B) (P : PairedPacket G C) (q : B →+ C) (I : M → G →₀ ℂ)

/-- A packet identity for induction, in the free complex vector space on
ambient irreducible classes. The homomorphism goes from the Levi component
group to the ambient one. -/
def Branching : Prop := L.WeightedIdentity P q (fun i => I (L.label i))
  (fun j => Finsupp.single (P.label j) 1)

namespace Branching
variable {L P q I} [Finite B] (h : L.Branching P q I)

private theorem single_coefficient (hp : P.MultiplicityFree) (χ : AddChar C ℂ) (j : P.Occ) :
    P.coefficient (fun k => Finsupp.single (P.label k) (1 : ℂ)) χ (P.label j) =
      if P.pairing j = χ then 1 else 0 := by
  rw [coefficient, Finsupp.finsetSum_apply, Fintype.sum_eq_single j]
  · split <;> simp
  · intro k hk
    have hn : P.label k ≠ P.label j := fun e => hk (hp e)
    split <;> simp [hn]

include h

theorem expansion (hl : Function.Injective L.pairing) (i : L.Occ) :
    I (L.label i) = ∑ j : P.Occ, if (P.pullback q).pairing j = L.pairing i then
      Finsupp.single (P.label j) 1 else 0 := by
  have he := WeightedIdentity.coefficients h (L.pairing i)
  rw [coefficient_eq hl] at he
  exact he

theorem multiplicity (hl : Function.Injective L.pairing) (hp : P.MultiplicityFree)
    (i : L.Occ) (j : P.Occ) : I (L.label i) (P.label j) =
      if (P.pullback q).pairing j = L.pairing i then 1 else 0 := by
  rw [h.expansion hl]
  exact single_coefficient (P := P.pullback q) hp (L.pairing i) j

theorem outside (hl : Function.Injective L.pairing) (i : L.Occ) {σ : G}
    (hn : σ ∉ Set.range P.label) : I (L.label i) σ = 0 := by
  rw [h.expansion hl, Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro j _
  have hj : P.label j ≠ σ := fun e => hn ⟨j,e⟩
  split <;> simp [hj]

theorem occurs_iff (hl : Function.Injective L.pairing) (hp : P.MultiplicityFree)
    (i : L.Occ) (j : P.Occ) : I (L.label i) (P.label j) ≠ 0 ↔
      ∀ b, P.pairing j (q b) = L.pairing i b := by
  rw [h.multiplicity hl hp]
  by_cases he : (P.pullback q).pairing j = L.pairing i
  · exact iff_of_true (by simp [he]) (fun b => DFunLike.congr_fun he b)
  · refine iff_of_false (by simp [he]) (fun ha => he ?_)
    ext b
    exact ha b

/-- Every restricted ambient character occurs on the Levi side. No
surjectivity assumption on the Levi pairing is needed. -/
theorem realizes (hp : P.MultiplicityFree) (j : P.Occ) :
    ∃ i, (P.pullback q).pairing j = L.pairing i := by
  by_contra! hn
  let χ := (P.pullback q).pairing j
  have he := WeightedIdentity.coefficients h χ
  have hz : L.coefficient (fun i => I (L.label i)) χ = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    exact ite_eq_right (Ne.symm (hn i))
  have hm := single_coefficient (P := P.pullback q) hp χ j
  rw [ite_eq_left rfl] at hm
  exact zero_ne_one ((congrArg (fun g : G →₀ ℂ => g (P.label j)) (hz.symm.trans he)).trans hm)

theorem unique_source (hl : Function.Injective L.pairing) (hp : P.MultiplicityFree)
    (j : P.Occ) : ∃! i, I (L.label i) (P.label j) ≠ 0 := by
  obtain ⟨i,hi⟩ := h.realizes hp j
  refine ⟨i,(h.occurs_iff hl hp i j).mpr (fun b => DFunLike.congr_fun hi b),fun k hk => hl ?_⟩
  ext b
  exact ((h.occurs_iff hl hp k j).mp hk b).symm.trans (DFunLike.congr_fun hi b)

omit h [Finite B] in
theorem of_expansion (hl : Function.Injective L.pairing)
    (hr : ∀ j, ∃ i, (P.pullback q).pairing j = L.pairing i)
    (he : ∀ i : L.Occ, I (L.label i) = ∑ j : P.Occ,
      if (P.pullback q).pairing j = L.pairing i then Finsupp.single (P.label j) 1 else 0) :
    L.Branching P q I := by
  intro b
  simp_rw [he, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨i,hi⟩ := hr j
  rw [Fintype.sum_eq_single i]
  · rw [ite_eq_left hi, ← hi]
    rfl
  · intro k hk
    rw [ite_eq_right (fun e => hk (hl (e.symm.trans hi))), smul_zero]

end Branching
end Langlands.Endoscopy.Packet.PairedPacket

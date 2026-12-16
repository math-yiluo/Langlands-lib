import Langlands.Endoscopy.Packet.ComponentDescent

/-! # Extracting derivatives from the weighted packet identity -/

noncomputable section
namespace Langlands.Endoscopy.Packet.PairedPacket
open scoped Classical
variable {I J B C V : Type*} [AddCommGroup B] [AddCommGroup C] [AddCommGroup V] [Module ℂ V]
    (P : PairedPacket I B) (Q : PairedPacket J C) (q : B →+ C)
    (D : P.Occ → V) (T : Q.Occ → V)

/-- The identity of weighted sums on component groups after removal of the
transfer scalars, with values in a complex vector space. -/
def WeightedIdentity : Prop :=
  ∀ b, ∑ i, P.pairing i b • D i = ∑ j, Q.pairing j (q b) • T j

/-- Total coefficient over a character, keeping all occurrences. -/
def coefficient (χ : AddChar B ℂ) : V := ∑ i, if P.pairing i = χ then D i else 0

private theorem extract [Fintype B] (χ : AddChar B ℂ) :
    (∑ b, χ (-b) • ∑ i, P.pairing i b • D i) =
      (Fintype.card B : ℂ) • P.coefficient D χ := by
  simp only [coefficient,Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he (b : B) : χ (-b) • P.pairing i b • D i = (P.pairing i - χ) b • D i := by
    rw [smul_smul, AddChar.sub_apply, mul_comm]
  simp only [he, ← Finset.sum_smul, AddChar.sum_eq_ite, sub_eq_zero]
  split_ifs <;> simp

variable {P Q q D T} [Finite B]

theorem WeightedIdentity.coefficients (h : P.WeightedIdentity Q q D T) (χ : AddChar B ℂ) :
    P.coefficient D χ = (Q.pullback q).coefficient T χ := by
  let := Fintype.ofFinite B
  have hn : (Fintype.card B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply smul_right_injective V hn
  refine (extract P D χ).symm.trans (Eq.trans ?_ (extract (Q.pullback q) T χ))
  exact Finset.sum_congr rfl fun b _ => congrArg (fun v : V => χ (-b) • v) (h b)

omit [Finite B] [Module ℂ V] in
theorem coefficient_eq (hp : Function.Injective P.pairing) (D : P.Occ → V) (i : P.Occ) :
    P.coefficient D (P.pairing i) = D i := by
  rw [coefficient, Fintype.sum_eq_single i]
  · simp
  · intro j hji
    exact ite_eq_right (fun e => hji (hp e))

theorem WeightedIdentity.matching (h : P.WeightedIdentity Q q D T)
    (hp : Function.Injective P.pairing) (hq : Function.Injective Q.pairing)
    (hs : Function.Surjective q) {i : P.Occ} {j : Q.Occ}
    (he : ∀ b, P.pairing i b = Q.pairing j (q b)) : D i = T j := by
  have he' : P.pairing i = (Q.pullback q).pairing j := by ext b; exact he b
  have hi : Function.Injective (Q.pullback q).pairing :=
    (AddChar.compAddMonoidHom_injective_left q hs).comp hq
  rw [← coefficient_eq hp D i, h.coefficients, he']
  exact coefficient_eq hi T j

theorem WeightedIdentity.zero_of_not_descends (h : P.WeightedIdentity Q q D T)
    (hp : Function.Injective P.pairing) {i : P.Occ} (hn : ¬CharacterDescends q (P.pairing i)) :
    D i = 0 := by
  rw [← coefficient_eq hp D i, h.coefficients]
  change (∑ j, if (Q.pullback q).pairing j = P.pairing i then T j else 0) = 0
  apply Finset.sum_eq_zero
  intro j _
  apply ite_eq_right
  intro he
  exact hn ⟨Q.pairing j, fun b => DFunLike.congr_fun he.symm b⟩

theorem WeightedIdentity.nonzero_iff (h : P.WeightedIdentity Q q D T)
    (hp : Function.Injective P.pairing) (hq : Function.Bijective Q.pairing)
    (hs : Function.Surjective q) (ht : ∀ j, T j ≠ 0) (i : P.Occ) :
    D i ≠ 0 ↔ CharacterDescends q (P.pairing i) := by
  constructor
  · exact fun hn => Classical.byContradiction (fun he => hn (h.zero_of_not_descends hp he))
  · rintro ⟨ψ,hψ⟩
    obtain ⟨j,rfl⟩ := hq.2 ψ
    rw [h.matching hp hq.1 hs hψ]
    exact ht j

end Langlands.Endoscopy.Packet.PairedPacket

import Langlands.Endoscopy.Packet.Branching

/-! # Branching with repeated labels and characters -/

noncomputable section
namespace Langlands.Endoscopy.Packet.PairedPacket
open scoped Classical
variable {M G B C : Type*} [AddCommGroup B] [AddCommGroup C]

/-- Occurrences with both a prescribed character and a prescribed label. -/
def jointFiber (P : PairedPacket G B) (χ : AddChar B ℂ) (σ : G) : Finset P.Occ :=
  Finset.univ.filter fun j => P.pairing j = χ ∧ P.label j = σ

variable {L : PairedPacket M B} {P : PairedPacket G C} {q : B →+ C} {I : M → G →₀ ℂ}
    [Finite B] (h : L.Branching P q I)

namespace Branching
include h

/-- The coefficient of a fixed label and character sums the multiplicities
on the first packet and counts the corresponding occurrences on the second. -/
theorem sum_eq_card (χ : AddChar B ℂ) (σ : G) :
    ∑ i : L.Occ, (if L.pairing i = χ then (I (L.label i) σ).re else 0) =
      (((P.pullback q).jointFiber χ σ).card : ℝ) := by
  have e := congrArg (fun v : G →₀ ℂ => (v σ).re) (WeightedIdentity.coefficients h χ)
  simp only [coefficient, Finsupp.finsetSum_apply, Complex.re_sum] at e
  rw [jointFiber, ← Finset.sum_boole]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (e.trans (Finset.sum_congr rfl fun j _ => ?_))
  · split <;> simp
  · change ((if (P.pullback q).pairing j = χ then Finsupp.single (P.label j) (1 : ℂ) else 0) σ).re =
      if (P.pullback q).pairing j = χ ∧ P.label j = σ then 1 else 0
    by_cases hp : (P.pullback q).pairing j = χ <;>
      by_cases hl : P.label j = σ <;> simp [hp,hl]

/-- Every occurrence on the second side comes from a positive coefficient
on the first side with exactly its restricted character. -/
theorem exists_source (j : P.Occ) :
    ∃ i, L.pairing i = (P.pullback q).pairing j ∧ 0 < (I (L.label i) (P.label j)).re := by
  have hj : j ∈ (P.pullback q).jointFiber ((P.pullback q).pairing j) (P.label j) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,rfl⟩
  have hpos : (0 : ℝ) < ((P.pullback q).jointFiber ((P.pullback q).pairing j) (P.label j)).card := by
    exact_mod_cast (Finset.card_pos.mpr ⟨j,hj⟩)
  rw [← h.sum_eq_card] at hpos
  by_contra! hn
  apply hpos.not_ge
  refine Finset.sum_nonpos fun i _ => ?_
  split
  · exact hn i (by assumption)
  · exact le_rfl

/-- For nonnegative multiplicities, each positive coefficient has a target
occurrence with the appropriate label and character. -/
theorem exists_target (i : L.Occ) (σ : G) (hn : ∀ k, 0 ≤ (I (L.label k) σ).re)
    (hi : 0 < (I (L.label i) σ).re) :
    ∃ j : P.Occ, (P.pullback q).pairing j = L.pairing i ∧ P.label j = σ := by
  have hpos : (0 : ℝ) < ((P.pullback q).jointFiber (L.pairing i) σ).card := by
    rw [← h.sum_eq_card]
    refine Finset.sum_pos' (fun k _ => ?_) ⟨i, Finset.mem_univ _, by simpa using hi⟩
    split
    · exact hn k
    · exact le_rfl
  have hc : 0 < ((P.pullback q).jointFiber (L.pairing i) σ).card := by exact_mod_cast hpos
  obtain ⟨j,hj⟩ := Finset.card_pos.mp hc
  exact ⟨j,(Finset.mem_filter.mp hj).2⟩

end Branching
end Langlands.Endoscopy.Packet.PairedPacket

import Langlands.Endoscopy.CoTempered.MixedRank

/-! # The parity of the mixed rank quotient -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Parameter Parameter.DualPairs Packet Langlands.VirtualRepresentation.Weil
open scoped Classical

universe u w

/-- A split whose second part is one string detects the overlap parity at that occurrence. -/
private theorem MixedRank.sign_quotient {α ι : Type*} [Fintype ι] {D : α → α} {a : ι → ℕ}
    (S : ∀ j, WeightString D (a j)) (hD : Function.Involutive D) (i : ι)
    (P N : Multiset α) (ht : P + N = ∑ j, (S j).classes) (hn : N = (S i).classes) :
    (-1 : ℂ) ^ pairCount D (P + N) / ((-1 : ℂ) ^ pairCount D P * (-1 : ℂ) ^ pairCount D N) =
      parityCharacter (overlapParity D (fun j => (S j).classes) (e i)) := by
  have hN : N.map D = N := by rw [hn, WeightString.classes_stable]
  have hT : (P + N).map D = P + N := by
    rw [ht]
    change Multiset.mapAddMonoidHom D (∑ j, (S j).classes) = _
    simp only [map_sum, Multiset.mapAddMonoidHom_apply, WeightString.classes_stable]
  rw [Multiset.map_add, hN] at hT
  have hP := add_right_cancel hT
  rw [pairCount_union D P N hD hP hN, pow_add, pow_add, mul_div_cancel_left₀ _ (by simp),
    ← parityCharacter_natCast, ← overlapWeight_add D P N, overlapParity_e, ht, hn]

/-- Splitting off the last GL block gives a rank sign quotient equal to the diagonal
correction at its Weil label and length, for both ordinary and conjugate duality. -/
theorem mixedRank : MixedRankStatement.{u,w} := by
  intro p hp F E lift m d X W hW M Δ
  have hD : Function.Involutive (MixedRank.dual lift) := by
    cases lift with
    | none => exact dualBasisEquiv_apply_apply
    | some s => exact s.conjugateDual_involutive
  have ht := Δ.total
  rw [Fin.sum_univ_castSucc] at ht
  unfold MixedCross.sign
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_one]
  refine (MixedRank.sign_quotient Δ.strings hD Δ.i _ _ ht Δ.minus).trans ?_
  obtain ⟨hρ, ha⟩ := Prod.mk.inj Δ.gl
  rw [← Δ.blocks, ← hρ, ← ha, correction_ofFamily]
  split_ifs with hi
  · rw [overlapParity_e, WeightString.overlapWeight_even _ _ hD hi, AddChar.map_zero_eq_one]
  · rw [overlapParity_odd_sign Δ.strings hD Δ.i _ (Δ.fixed Δ.i) (Δ.middle Δ.i hi),
      middleMultiplicity_eq Δ.strings (fun j => Δ.basis (Δ.ρ j)) Δ.middle
        (fun j k h => Δ.parity j k (Δ.basis.injective h)) Δ.i hi]
    congr 3
    ext j
    simp only [Finset.mem_filter, Δ.basis.injective.eq_iff]

end Langlands.Endoscopy.CoTempered

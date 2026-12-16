import Langlands.Global.GeneralLinearResidualDatumWeylSupport
import Langlands.Global.GeneralLinearResidualDatumBlockSum

/-! # Permutation cancellation for the continued block sum -/
noncomputable section
open NumberField
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Langlands.Global.GeneralLinearResidual

namespace HeightIntervalChart
variable {b : ℕ} {d : Fin b → ℕ} {D : HeightIntervalChart b}

theorem MatchesRanks.alignedPairs (hD : D.MatchesRanks d) (t : Fin D.k → ℤ)
    {P : Finset (Fin D.k × Fin D.k)} (hP : ∀ p ∈ P, D.d p.1 = D.d p.2) (n : ℤ) :
    ∀ q ∈ D.alignedPairs t P n, d q.1 = d q.2 := by
  intro q hq
  obtain ⟨p, hp, hq⟩ := Finset.mem_biUnion.mp hq
  have he := hP p hp
  rw [← ((D.mem_pairFibre t).mp hq).1] at he
  exact Nat.succ.inj ((hD q.1).symm.trans (he.trans (hD q.2)))

end HeightIntervalChart

namespace DatumGramContour
variable {F : Type} [Field F] [NumberField F] {a b : ℕ} {d : Fin b → ℕ}
    {hd : ∑ i, (d i + 1) = a + 1} (C : DatumGramContour F a d hd) (hc : C.HasCorootChart)
local notation "W" => Equiv.Perm (Fin b)
local notation "Y" => (Fin b → ℝ)
local notation "Z" => (Fin b → ℂ)

/-- One continued term indexed by a source-to-target block permutation.
Only the restriction to `weylSlots` enters the sum. -/
def slotTerm (f : Y → ℂ) (g : Fin C.l → Z → ℂ) (y z : Y) (w : W) (s : Z) : ℂ :=
  C.slotWeight hc f y z w s * g (C.indexOfSlot hc w) s

theorem blockSum_eq_sum_slotTerm (f : Y → ℂ) (g : Fin C.l → Z → ℂ) (y z : Y) (s : Z) :
    C.blockSum hc f g y z s = ∑ w ∈ C.weylSlots hc, C.slotTerm hc f g y z w s := by
  rw [blockSum, weylSlots, Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : (C.weylSlot hc i)⁻¹ = C.weylOrder hc i := inv_inv _
  rw [slotTerm, slotWeight, he, C.indexOfSlot_apply, mul_right_comm]

variable {Z₀ S : Finset (Fin b × Fin b)} {U : Set (Fin b → ℂ)}

/-- Sign reversal for the unweighted coefficients and a holomorphic clearing
of the whole sum suffice for joint cancellation. -/
theorem slotTerm_cancellation (f : Y → ℂ) (g : Fin C.l → Z → ℂ) (y z : Y)
    (hor : ∀ p ∈ Z₀, p.swap ∉ Z₀) (hr : ∀ p ∈ Z₀, d p.1 = d p.2)
    (hneg : ∀ p ∈ Z₀, ∀ s ∈ U, s p.1 = s p.2 → coordinateDifferenceProduct S 1 s ≠ 0 →
      ∀ w ∈ C.weylSlots hc, g (C.indexOfSlot hc (w * Equiv.swap p.1 p.2)) s =
        -g (C.indexOfSlot hc w) s)
    (hclear : ∃ H : Z → ℂ, DifferentiableOn ℂ H U ∧ ∀ s ∈ U,
      coordinateDifferenceProduct S 1 s ≠ 0 →
      H s = coordinateDifferenceProduct S 1 s * C.blockSum hc f g y z s) :
    HasPermutationCancellation Z₀ S (C.weylSlots hc) (C.slotTerm hc f g y z) U := by
  obtain ⟨H, hH, he⟩ := hclear
  refine ⟨hor, fun p hp _ hw => C.swap_mem_weylSlots hc hw (hr p hp), ?_, H, hH, ?_⟩
  · intro p hp s hs heq hn w hw
    rw [slotTerm, slotTerm, C.slotWeight_swap hc f y z hw (hr p hp) heq,
      hneg p hp s hs heq hn w hw, mul_neg]
  · intro s hs hn
    rw [he s hs hn, C.blockSum_eq_sum_slotTerm hc, smul_eq_mul]

/-- Cancellation on all aligned equality hyperplanes for an oriented
collection of equal-rank interval pairs. -/
theorem slotTerm_aligned_cancellation (f : Y → ℂ) (g : Fin C.l → Z → ℂ) (y z : Y)
    {D : HeightIntervalChart b} (hD : D.MatchesRanks d) (t : Fin D.k → ℤ)
    (P : Finset (Fin D.k × Fin D.k)) (hor : ∀ p ∈ P, p.swap ∉ P)
    (hr : ∀ p ∈ P, D.d p.1 = D.d p.2)
    (hneg : ∀ p ∈ D.alignedPairs t P 0, ∀ s ∈ U, s p.1 = s p.2 →
      D.alignedDenominator t P s ≠ 0 → ∀ w ∈ C.weylSlots hc,
      g (C.indexOfSlot hc (w * Equiv.swap p.1 p.2)) s = -g (C.indexOfSlot hc w) s)
    (hclear : ∃ H : Z → ℂ, DifferentiableOn ℂ H U ∧ ∀ s ∈ U,
      D.alignedDenominator t P s ≠ 0 →
      H s = D.alignedDenominator t P s * C.blockSum hc f g y z s) :
    HasPermutationCancellation (D.alignedPairs t P 0) (D.alignedPairs t P 1)
      (C.weylSlots hc) (C.slotTerm hc f g y z) U :=
  C.slotTerm_cancellation hc f g y z (D.alignedPairs_oriented t P hor 0)
    (hD.alignedPairs t hr 0) hneg hclear

end DatumGramContour
end Langlands.Global.GeneralLinearResidual

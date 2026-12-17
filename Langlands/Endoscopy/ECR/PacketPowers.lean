import Langlands.Endoscopy.ECR.StableSubspace

/-! # Integral packet powers and vanishing one order above the top -/

noncomputable section
namespace Langlands.Endoscopy.ECR
open Packet DerivativeRank
open scoped Classical
variable {U I J B C : Type*} [AddCommGroup B] [AddCommGroup C]
    {F G : Module.End ℕ (U →₀ ℕ)} {s : I ↪ U} {t : J ↪ U}
    {L : PairedPacket I B} {M : PairedPacket J C} {k : ℕ} {ε : ℂ}

namespace DerivativeRank

/-- Packet sum with its actual natural multiplicities in the ambient set of labels. -/
def rawPacket (s : I ↪ U) (L : PairedPacket I B) : U →₀ ℕ :=
  ∑ i, Finsupp.single (s (L.label i)) 1

theorem rawPacket_apply (q : J) :
    (((F ^ k) (rawPacket s L) (t q) : ℕ) : ℂ) =
      (k.factorial : ℂ) * (∑ i, coeff F k s t (L.label i)) q := by
  simp only [rawPacket,map_sum,Finsupp.finsetSum_apply,coeff_apply,Nat.cast_sum,
    ← Finset.mul_sum,mul_inv_cancel_left₀ (show (k.factorial : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]

end DerivativeRank

namespace TwistedJacquet
variable (H : TwistedJacquet L M (coeff F k s t)
    (coeff F (k+1) s (Function.Embedding.refl U)) k ε)
include H

/-- Read all coordinates at the next order, then clear the denominator. -/
theorem raw_above : (F ^ (k+1)) (rawPacket s L) = 0 := by
  ext a
  apply Nat.cast_injective (R := ℂ)
  have he := rawPacket_apply (t := Function.Embedding.refl U) (s := s) (L := L)
    (F := F) (k := k+1) a
  rw [← H.read_above,H.stable_above,map_zero,Finsupp.zero_apply,mul_zero] at he
  exact he.trans Nat.cast_zero.symm

theorem member_above (i : L.Occ) : (F ^ (k+1)) (Finsupp.single (s (L.label i)) 1) = 0 := by
  ext a
  have he := congrArg (fun v : U →₀ ℕ => v a) H.raw_above
  simp only [rawPacket,map_sum,Finsupp.finsetSum_apply,Finsupp.zero_apply] at he
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Nat.zero_le
    ((F ^ (k+1)) (Finsupp.single (s (L.label j)) 1) a))).mp he i (Finset.mem_univ i)

variable (hc : CuspidalDerivative F G)
    (hint : ∀ i a, k.factorial ∣ (F ^ k) (Finsupp.single (s (L.label i)) 1) a)
include hc hint

private theorem member_hit (i : L.Occ) (q : J) (hn : coeff F k s t (L.label i) q ≠ 0) :
    (F ^ k) (Finsupp.single (s (L.label i)) 1) = k.factorial • Finsupp.single (t q) 1 := by
  have hp : coeff F k s t (L.label i) ≠ 0 := fun h => hn (by rw [h]; rfl)
  obtain ⟨a,ha⟩ := hc.highest k _ (H.member_above i) (power_ne_zero hp) (hint i)
  have he : a = t q := by
    by_contra h
    exact hn (by simp [coeff_apply,ha,h])
  exact he ▸ ha

/-- Integrality is required only on the source packet in the top degree.
Neither support in a prescribed rank nor next-order divisibility is needed. -/
theorem stable_integral (hl : L.MultiplicityFree) : L.StableDerivative M (coeff F k s t) ε := by
  have hit (i : L.Occ) (q : J) (hn : coeff F k s t (L.label i) q ≠ 0) :
      coeff F k s t (L.label i) q = 1 := by
    simp [coeff_apply,H.member_hit hc hint i q hn,Nat.factorial_ne_zero]
  refine ⟨?_,?_,by rw [← H.read_top,H.stable_top,map_smul,H.read_finish]⟩
  · intro i q
    by_cases h : coeff F k s t (L.label i) q = 0
    · exact ⟨0,by rw [h,Nat.cast_zero]⟩
    · exact ⟨1,by rw [hit i q h,Nat.cast_one]⟩
  · intro q
    rw [Finsupp.finsetSum_apply]
    by_cases hn : ∃ i, coeff F k s t (L.label i) q ≠ 0
    · obtain ⟨i,hi⟩ := hn
      right
      rw [Fintype.sum_eq_single i]
      · exact hit i q hi
      · intro j hji
        by_contra hj
        apply hji
        apply hl
        apply s.injective
        exact hc.unique k _ _ (H.member_above j)
          (power_ne_zero (show coeff F k s t (L.label j) ≠ 0 from fun h => hj (by rw [h]; rfl)))
          ((H.member_hit hc hint j q hj).trans (H.member_hit hc hint i q hi).symm) (hint j)
    · push Not at hn
      exact Or.inl (Finset.sum_eq_zero (fun i _ => hn i))

end TwistedJacquet
end Langlands.Endoscopy.ECR

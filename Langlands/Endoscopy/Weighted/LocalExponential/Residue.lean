import Mathlib.Topology.Algebra.Valued.NormedValued
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Algebra.Ring.GeomSum

/-! # Residue tests for the two character evaluations -/

noncomputable section

namespace Langlands.Endoscopy.Weighted.LocalExp

variable {L : Type*} [NormedField L] [IsUltrametricDist L] {p : ℕ} [Fact p.Prime]

local notation "O" => Valuation.valuationSubring (NormedField.valuation (K := L))
local notation "r" => IsLocalRing.residue O

private theorem residue_zero (x : O) : r x = 0 ↔ ‖(x : L)‖ < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
  rfl

private theorem residue_one (x : O) : r x = 1 ↔ ‖(x : L) - 1‖ < 1 := by
  rw [← sub_eq_zero, ← map_one r, ← map_sub, residue_zero]
  rfl

theorem residue_char (hp : ‖(p : L)‖ < 1) : CharP (IsLocalRing.ResidueField O) p := by
  apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
  rw [← map_natCast r, residue_zero]
  simpa using hp

theorem norm_nat_lt_one (hp : ‖(p : L)‖ < 1) (k : ℕ) :
    p ∣ k ↔ ‖(k : L)‖ < 1 := by
  let := residue_char hp
  rw [← CharP.cast_eq_zero_iff (IsLocalRing.ResidueField O) p, ← map_natCast r, residue_zero]
  simp

theorem norm_eq_one_of_close {z : L} (hz : ‖z - 1‖ < 1) : ‖z‖ = 1 := by
  have h : ‖z - 1‖ ≠ ‖(1 : L)‖ := by rw [norm_one]; exact hz.ne
  simpa only [sub_add_cancel, norm_one, max_eq_right hz.le] using
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h

theorem norm_sub_one_of_pow {z : L} (hp : ‖(p : L)‖ < 1) (n : ℕ)
    (hz : ‖z ^ (p ^ n) - 1‖ < 1) : ‖z - 1‖ < 1 := by
  let := residue_char hp
  have hzn := norm_eq_one_of_close hz
  rw [norm_pow] at hzn
  have hle : ‖z‖ ≤ 1 := by
    by_contra! h
    exact hzn.not_gt (one_lt_pow₀ h (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
  let u : O := ⟨z,hle⟩
  have hu : r (u ^ (p ^ n)) = 1 := (residue_one _).mpr hz
  rw [map_pow] at hu
  apply (residue_one u).mp
  apply sub_eq_zero.mp
  apply eq_zero_of_pow_eq_zero (n := p ^ n)
  rw [sub_pow_char_pow, hu, one_pow, sub_self]

theorem norm_pow_sub_one (hp : ‖(p : L)‖ < 1) (k : ℕ) (hk : p.Coprime k)
    {z : L} (hz : ‖z - 1‖ < 1) : ‖z ^ k - 1‖ = ‖z - 1‖ := by
  let := residue_char hp
  let u : O := ⟨z, (norm_eq_one_of_close hz).le⟩
  let S := ∑ i ∈ Finset.range k, u ^ i
  have hr : r S ≠ 0 := by
    have hu : r u = 1 := (residue_one _).mpr hz
    simpa [S, hu, CharP.cast_eq_zero_iff (IsLocalRing.ResidueField O) p] using
      (Fact.out : p.Prime).coprime_iff_not_dvd.mp hk
  have hS : ‖(S : L)‖ = 1 :=
    le_antisymm (show ‖(S : L)‖ ≤ 1 from S.property)
      (le_of_not_gt fun h => hr ((residue_zero S).mpr h))
  have he : (S : L) * (z-1) = z ^ k - 1 := by
    simpa [S, u] using congrArg (fun t : O => (t : L)) (geom_sum_mul u k)
  rw [← he, norm_mul, hS, one_mul]

theorem norm_div_sub_one {z w : L} (hw : ‖w - 1‖ < 1) :
    ‖z / w - 1‖ ≤ max ‖z - 1‖ ‖w - 1‖ := by
  have h := norm_eq_one_of_close hw
  have hne : w ≠ 0 := norm_ne_zero_iff.mp (h.trans_ne one_ne_zero)
  rw [div_sub_one hne, norm_div, h, div_one, ← sub_sub_sub_cancel_right z w 1]
  simpa only [sub_eq_add_neg, norm_neg] using
    IsUltrametricDist.norm_add_le_max (z - 1) (-(w - 1))

end Langlands.Endoscopy.Weighted.LocalExp

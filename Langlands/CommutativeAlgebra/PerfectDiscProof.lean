import Langlands.CommutativeAlgebra.PerfectDisc
import StacksFrontier.RingTheory.DiscreteValuationRing.EqualCharacteristicStructure
import StacksFrontier.RingTheory.MvPowerSeries.HomExt
import Mathlib.Algebra.CharP.Algebra

/-! # Uniqueness of coordinates with a prescribed parameter -/

namespace Langlands.CommutativeAlgebra

open IsLocalRing

universe u v

private theorem disc_ext (p : ℕ) [hp : Fact p.Prime] {R : Type u}
    [CommRing R] [IsLocalRing R] [IsHausdorff (maximalIdeal R) R] [CharP R p]
    {k : Type v} [Field k] [PerfectRing k p]
    (f g : PowerSeries k →+* R) (hX : f PowerSeries.X = g PowerSeries.X)
    (hm : f PowerSeries.X ∈ maximalIdeal R)
    (hc : ∀ a, residue R (f (PowerSeries.C a)) = residue R (g (PowerSeries.C a))) : f = g := by
  refine powerSeries_hom_ext (maximalIdeal R) f g (fun a ↦ ?_) hX hm
  refine sub_eq_zero.mp (IsHausdorff.haus (I := maximalIdeal R) (M := R) inferInstance _ ?_)
  intro n
  obtain ⟨b, hb⟩ := (powMulEquiv k (p ^ n)).surjective a
  change b ^ (p ^ n) = a at hb
  have h : f (PowerSeries.C b) - g (PowerSeries.C b) ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff, map_sub, hc, sub_self]
  have hn : n ≤ p ^ n := (Nat.lt_two_pow_self (n := n)).le.trans
    (Nat.pow_le_pow_left hp.out.two_le _)
  rw [← hb, map_pow, map_pow, map_pow, ← sub_pow_char_pow]
  simpa [SModEq.sub_mem] using Ideal.pow_le_pow_right hn (Ideal.pow_mem_pow h (p ^ n))

/-- The chosen uniformizer gives coordinates functorial in perfect coefficients. -/
theorem perfectDisc : PerfectDiscStatement.{u,v} := by
  intro p hp R _ _ _ _ _ _ π hπ
  have : CharP (ResidueField R) p := CharP.of_ringHom_of_ne_zero (residue R) p hp.out.ne_zero
  have hchar : (ringChar (ResidueField R) : R) = 0 := by
    rw [ringChar.eq (ResidueField R) p, CharP.cast_eq_zero]
  obtain ⟨e, he, hc⟩ := Stacks.EppTheorem.exists_powerSeriesRingEquiv_of_irreducible R hchar hπ
  have hm : π ∈ maximalIdeal R := hπ.not_isUnit
  refine ⟨e, ⟨he, hc, ?_⟩, ?_⟩
  · intro k _ _ ι f hf hr x
    have h : f = e.toRingHom.comp (PowerSeries.map ι) := by
      apply disc_ext p
      · simp [hf, he]
      · exact hf.symm ▸ hm
      · intro a
        simp [hr, hc]
    exact DFunLike.congr_fun h x
  · rintro e' ⟨he', hc', -⟩
    have h : e'.toRingHom = e.toRingHom := by
      apply disc_ext p
      · exact he'.trans he.symm
      · change e' PowerSeries.X ∈ maximalIdeal R
        rwa [he']
      · exact fun a ↦ (hc' a).trans (hc a).symm
    apply RingEquiv.ext
    intro x
    change e'.toRingHom x = e.toRingHom x
    rw [h]

end Langlands.CommutativeAlgebra

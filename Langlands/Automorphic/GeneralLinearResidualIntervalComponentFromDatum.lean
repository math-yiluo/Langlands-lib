import Langlands.Automorphic.GeneralLinearCuspidalDatumDetectionStatement
import Langlands.Automorphic.GeneralLinearCuspidalDatumIntervalComponentStatement
import Langlands.Automorphic.GeneralLinearResidualIntervalComponentStatement

/-! # Interval components of the residual spectrum from the cuspidal data

Detection of the noncuspidal spectrum by the packet spaces of proper cuspidal data, together
with the interval components of each packet space, gives an interval component of every
noncuspidal irreducible summand of canonical `L²([GL_{r+1}])`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory

set_option autoImplicit false

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global Langlands.GroupScheme RestrictionSplitCentre

/-- The number of blocks of a grouping into intervals is the sum of the interval lengths. -/
theorem sum_intervalLengths_eq_of_equiv {l k : ℕ} (m : Fin l → ℕ)
    (e : (Σ i, Fin (m i)) ≃ Fin k) : ∑ i, m i = k := by
  have h := Fintype.card_congr e
  simpa [Fintype.card_sigma] using h

set_option maxHeartbeats 1000000 in
/-- `GeneralLinearCuspidalDatumDetectionStatement` and
`GeneralLinearCuspidalDatumIntervalComponentStatement` imply
`GeneralLinearResidualIntervalComponentStatement`. -/
theorem generalLinearResidualIntervalComponent_of_cuspidalDatum
    (hD : GeneralLinearCuspidalDatumDetectionStatement)
    (hE : GeneralLinearCuspidalDatumIntervalComponentStatement) :
    GeneralLinearResidualIntervalComponentStatement := by
  intro F _ _ _ r P _ hnC
  obtain ⟨y, hyP, hyC⟩ := IsConcreteLE.not_le_iff_exists.1 hnC
  have hdet : ∃ (k : ℕ) (d : Fin k → ℕ) (hd : ∑ j, (d j + 1) = r + 1)
      (S : ∀ j, CuspidalOperatorRealization F (d j)),
      1 < k ∧ (∀ j, CuspidalPairPoles.IsTrivialOnSplitCentre (S j)) ∧
        ∃ v ∈ cuspidalDatumPacketSpace F r d hd S, inner ℂ v y ≠ 0 := by
    by_contra h
    refine hyC (hD F r y fun k d hd S hk hS v hv => ?_)
    by_contra hne
    exact h ⟨k, d, hd, S, hk, hS, v, hv, hne⟩
  obtain ⟨k, d, hd, S, hk, hS, hvy⟩ := hdet
  obtain ⟨l, m, c, e, hsize, Q, dz, B, hHaar, hc, -, hBy, hInv, hHecke⟩ :=
    hE F r k d hd S hS y hvy
  have hsum := sum_intervalLengths_eq_of_equiv m e
  refine ⟨l, m, fun i => d (c i), hsize, fun i => S (c i), Q, dz, B, hHaar, ?_, ?_, ?_,
    fun i => hS (c i), ⟨y, hyP, hBy⟩, fun g x _ hx => hInv g x hx, fun p hp => ?_⟩
  · rcases Nat.eq_zero_or_pos l with h | h
    · subst h
      simp at hsum
      omega
    · exact h
  · intro i
    obtain ⟨u, -⟩ := hc i
    exact u.pos
  · omega
  · obtain ⟨a, ha, hx⟩ := hHecke p hp
    refine ⟨a, ha, ?_⟩
    intro x t _ hxt
    exact hx x t hxt

end Langlands.Automorphic.DiscreteHeckeIsolation

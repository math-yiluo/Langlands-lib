import Langlands.AllFieldBZ.Representation.Classification.SegmentIntegralCoordinates
import Langlands.AllFieldBZ.Representation.Classification.SegmentSocleExistenceProof

/-! Integral twist freeness follows from injectivity of actual segment members. -/

namespace Langlands.AllFieldBZ.Classification

open LocalFieldPackage.TopologicalData

universe uF uV

/-- The integral determinant twists of an actual positive-rank
supercuspidal class form a free orbit. -/
theorem cuspidalIntegralTwistFreeness {F : LocalFieldPackage.{uF}} (T : F.TopologicalData) :
    CuspidalIntegralTwistFreeness.{uF,uV} T := by
  intro ρ k
  constructor
  · intro h
    let Δ : Segment.{uV,uF} T := ⟨ρ, 1, Nat.one_pos⟩
    have hnat (m : ℕ) (hm : ρ.twist (m : ℝ) = ρ) : m = 0 :=
      segment_member_injective T Δ (by simpa [Δ, Segment.member] using hm)
    have hpos (j : ℤ) (hj : 0 ≤ j) (he : ρ.twist (j : ℝ) = ρ) : j = 0 := by
      have hj' : (j.toNat : ℝ) = (j : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hj
      have h := hnat j.toNat (by rw [hj']; exact he)
      omega
    by_cases hk : 0 ≤ k
    · exact hpos k hk h
    · have he := congrArg (fun σ : CuspidalDatum.{uV,uF} T => σ.twist (-(k : ℝ))) h
      have hneg : ρ.twist ((-k : ℤ) : ℝ) = ρ := by
        simpa only [Int.cast_neg, CuspidalDatum.twist_twist, neg_add_cancel,
          CuspidalDatum.twist_zero] using he.symm
      exact neg_eq_zero.mp (hpos (-k) (by omega) hneg)
  · rintro rfl
    simp

end Langlands.AllFieldBZ.Classification

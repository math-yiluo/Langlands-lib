import Langlands.Endoscopy.GlobalPacket.Blocks

/-! # The determinant index for even orthogonal parameters -/

namespace Langlands.Endoscopy.GlobalPacket
open Packet

universe u

/-- The full block signs leave two determinant cosets exactly when every block
has even degree. -/
theorem evenOrbit : EvenOrbitStatement.{u} := by
  classical
  intro F _ _ _ s _
  unfold Blocks.evenOrbitCount
  split_ifs with h
  · have hr : LinearMap.range s.family.det = ⊥ := by
      apply LinearMap.range_eq_bot.mpr
      apply LinearMap.ext
      intro x
      change (∑ i : s.Index, x i * (i.val.degree : ZMod 2)) = 0
      exact Finset.sum_eq_zero fun i _ => by rw [(h i).natCast_zmod_two, mul_zero]
    rw [Nat.card_congr (Submodule.quotEquivOfEqBot _ hr).toEquiv,
      Nat.card_eq_fintype_card, ZMod.card]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    have hodd : Odd (s.family.dim i) := Nat.not_even_iff_odd.mp hi
    have he : s.family.det (e i) = 1 := by
      simp [GoodFamily.det, dimParity, e, Finset.sum_ite_eq', hodd.natCast_zmod_two]
    have hr : LinearMap.range s.family.det = ⊤ := by
      apply LinearMap.range_eq_top.mpr
      intro a
      refine ⟨a • e i, ?_⟩
      rw [map_smul, he, smul_eq_mul, mul_one]
    rw [hr]
    exact Nat.card_unique

end Langlands.Endoscopy.GlobalPacket

import Langlands.Endoscopy.Generic.Sl2Kernel
import Langlands.Endoscopy.Generic.Sl2WeightsProof

/-! # Counting highest vectors by restricting to nonnegative weights -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Module

/-- On the sum of all nonnegative weight spaces the raising operator has
the same kernel, and its image omits exactly the first two summands. -/
theorem sl2Kernel : Sl2KernelStatement := by
  intro F _ _ V _ _ _ E H L he hel hhe hhl W
  obtain ⟨_, hi, _, hm⟩ := sl2Weights E H L he hel hhe hhl
  let B := fun j : ℤ => ⨆ i : ℕ, W (j + i)
  have step (j : ℤ) : finrank F (B j) = finrank F (W j) + finrank F (B (j + 1)) := by
    have hsum : W j ⊔ B (j + 1) = B j := by
      simpa only [B, Nat.cast_zero, Nat.cast_add, Nat.cast_one, add_zero, add_assoc,
        add_comm (1 : ℤ)] using (sup_iSup_nat_succ fun i : ℕ => W (j + i))
    have hd : Disjoint (W j) (B (j + 1)) := by
      refine (hi j).mono_right (iSup_le fun i => ?_)
      exact le_iSup_of_le (j + 1 + i) (le_iSup_of_le (show j + 1 + i ≠ j by omega) le_rfl)
    have hadd := (W j).finrank_sup_add_finrank_inf_eq (B (j + 1))
    rwa [hsum, hd.eq_bot, finrank_bot, add_zero] at hadd
  have hker : LinearMap.ker E ≤ B 0 := by
    simpa only [B, zero_add] using Sl2Weights.ker_le hel hhe he
  have hmap : (B 0).map E = B 2 := by
    unfold B
    rw [Submodule.map_iSup]
    refine iSup_congr fun i => ?_
    rw [zero_add, add_comm (2 : ℤ)]
    exact hm i (by omega)
  have hdim := (E.domRestrict (B 0)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, hmap, LinearMap.ker_domRestrict,
    (Submodule.comapSubtypeEquivOfLe hker).finrank_eq, step 0, zero_add, step 1,
    show (1 : ℤ) + 1 = 2 by decide] at hdim
  omega

end Langlands.Endoscopy.Generic

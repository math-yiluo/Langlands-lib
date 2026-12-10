import Langlands.Shimura.PEL.HarrisTaylorCMKottwitzHeckeCombinationLinear

/-! # Linearity of compact open Hecke combinations in their coefficients: proof

This module proves `LevelHeckeCombinationLinearStatement`. See
`HarrisTaylorCMKottwitzHeckeCombinationLinearProof.md`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open Langlands.Shimura.CompactOpenLevel

/-- The finite combination `levelHeckeCombination` is additive and homogeneous in its
coefficients and unchanged when the coefficients are mapped along a scalar tower
`k → k' → R`. -/
theorem levelHeckeCombinationLinear : LevelHeckeCombinationLinearStatement := by
  intro G _ _ _ Kc k _ k' _ _ R _ _ _ _ s c₁ c₂ a
  refine ⟨?_, ?_, ?_⟩
  · simp only [levelHeckeCombination, Pi.add_apply, map_add, add_smul, Finset.sum_add_distrib]
  · simp only [levelHeckeCombination, Pi.smul_apply, smul_eq_mul, map_mul, mul_smul,
      Finset.smul_sum]
  · simp only [levelHeckeCombination, ← IsScalarTower.algebraMap_apply]

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

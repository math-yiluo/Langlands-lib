import Langlands.Shimura.PEL.HarrisTaylorCMKottwitzHeckeCombinationLinear

/-! # Multiplicativity of the action of a compact open Hecke algebra: proof

This module proves `LevelHeckeActionMultiplicativeStatement`. See
`HarrisTaylorCMKottwitzHeckeActionMultiplicativeProof.md`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open Langlands.Shimura.CompactOpenLevel
open Langlands.Shimura.LevelHecke (LevelHeckeAlgebra)

/-- On a module over the level Hecke algebra with compatible `R`-scalars, the operator of a
product is the composite of the operators and the operator of a power is the power of the
operator. -/
theorem levelHeckeActionMultiplicative : LevelHeckeActionMultiplicativeStatement := by
  intro G _ _ _ Kc R _ M _ _ _ _ a b m
  have hmul : ∀ x y : LevelHeckeAlgebra R Kc.subgroup,
      DistribSMul.toLinearMap R M (x * y) =
        DistribSMul.toLinearMap R M x ∘ₗ DistribSMul.toLinearMap R M y := by
    intro x y
    ext v
    simp only [DistribSMul.toLinearMap_apply, LinearMap.comp_apply, mul_smul]
  refine ⟨hmul a b, ?_⟩
  induction m with
  | zero =>
    ext v
    simp only [pow_zero, DistribSMul.toLinearMap_apply, one_smul, Module.End.one_apply]
  | succ n ih =>
    rw [pow_succ, hmul, ih, pow_succ, Module.End.mul_eq_comp]

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

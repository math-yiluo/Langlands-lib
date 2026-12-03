import Langlands.Shimura.PEL.RightFrame.HarrisMiddleDegreeGaloisStatement
import Langlands.Shimura.Unitary.KottwitzGoodPrimesFactorization
import Langlands.Shimura.Unitary.KottwitzGoodPrimesProof
import Langlands.Shimura.Unitary.UnramifiedChartHeckeProof

/-! # Good primes for the middle-degree Galois representation

The cofiniteness of Kottwitz good primes and the commutativity of the chart Hecke algebras
give the level splitting and the factorization of the finite adelic representation over
its coefficient field. See `HarrisMiddleDegreeGoodPrimesProof.md`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

open NumberField _root_.Algebra
open Langlands.Shimura.CompactOpenLevel Langlands.Shimura.KottwitzUnramified

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  [Module.Finite ℚ A]

theorem harrisMiddleDegreeGoodPrimes : HarrisMiddleDegreeGoodPrimesStatement D := by
  intro U K _ _ V _ _ πf hadm hirr
  exact exists_goodPrimes_factorization D (kottwitzGoodPrimesCofinite D)
    (unramifiedChartHeckeCommutative D.toSecondKindInvolution (r + 1))
    (inverseOpposite U.obj) (AlgebraicClosure K) πf hadm hirr

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

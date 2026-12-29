import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-! # Order of characteristic coefficients on the disc -/

universe u v

namespace Langlands.Ngo.Local

/-- A rank defect modulo the uniformizer forces vanishing of low characteristic
coefficients to corresponding orders. -/
def DiscCharpolyOrderStatement : Prop :=
  ∀ {k : Type u} [Field k] {ι : Type v} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (PowerSeries k)) (r d : ℕ),
    (A.map PowerSeries.constantCoeff).rank + r + d ≤ Fintype.card ι →
      PowerSeries.X ^ d ∣ A.charpoly.coeff r

end Langlands.Ngo.Local

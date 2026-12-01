import Langlands.Correspondence.Laumon.VanishingCycles

/-!
# Reduction of the `ℓ`-adic proper exchange of vanishing cycles

The proper exchange of the vanishing-cycles triangles on strict charts with arbitrary condensed
coefficient rings (`VanishingCyclesProperExchangeStatement`) implies the proper exchange with
integral and rational `ℓ`-adic coefficients (`VanishingCyclesAdicProperExchangeStatement`).
This module only states the implication.
-/

universe u

namespace Langlands.Henniart.Laumon

/-- The proper exchange of the vanishing-cycles triangles on strict charts for every commutative
condensed coefficient ring (all four parts of `VanishingCyclesProperExchangeStatement`) implies
the proper exchange with integral and rational `ℓ`-adic coefficients: invertible exchanges at
derived complete bounded constructible `𝒪_L`-complexes and at bounded constructible
`ℚ̄_ℓ`-complexes, and the reductions and rationalizations of an integral exchange. -/
def VanishingCyclesAdicProperExchangeReductionStatement : Prop :=
  VanishingCyclesProperExchangeStatement.{u} → VanishingCyclesAdicProperExchangeStatement.{u}

end Langlands.Henniart.Laumon

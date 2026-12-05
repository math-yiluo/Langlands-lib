import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.LatticeReductionEulerCharacteristicReduction
import Langlands.Correspondence.Laumon.FiniteLocallyConstantGenericIsoProof
import Langlands.Correspondence.Laumon.LatticeReductionModelProof

/-!
# A lattice reduction has the same compact-support Euler characteristic

This module proves `LatticeReductionEulerCharacteristicStatement` by applying
`latticeReductionEulerCharacteristicReduction` to its two inputs:

* `finiteLocallyConstantGenericIso`, the proof of `FiniteLocallyConstantGenericIsoStatement`
  (on a nonempty open with integrally closed local rings of an integral locally noetherian
  scheme, finite locally constant étale sheaves of modules over a finite field with isomorphic
  generic Galois modules are isomorphic), and
* `latticeReductionModelStatement`, the proof of `LatticeReductionModelStatement` (the reduction
  of a stable lattice has a finite locally constant model with the same compact-support Euler
  characteristic).

## Main results

* `latticeReductionEulerCharacteristic : LatticeReductionEulerCharacteristicStatement`.
-/

universe u

namespace Langlands.Henniart.Laumon

/-- **A lattice reduction has the same compact-support Euler characteristic.** Let `X` be a
smooth integral curve over a finite field `k`, `ℓ ≠ char k` a prime, `U ⊆ X` a nonempty open,
`Λ` a finite field, `F` a lisse `ℓ`-adic sheaf on `U` and `F₀` a finite locally constant étale
sheaf of `Λ`-modules on `U` that is a lattice reduction of `F`. Then
`χ_c(U_k̄, F₀) = χ_c(U_k̄, F)`. -/
theorem latticeReductionEulerCharacteristic : LatticeReductionEulerCharacteristicStatement.{u} :=
  latticeReductionEulerCharacteristicReduction finiteLocallyConstantGenericIso
    latticeReductionModelStatement

end Langlands.Henniart.Laumon

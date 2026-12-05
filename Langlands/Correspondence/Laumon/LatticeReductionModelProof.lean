import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.LatticeReductionModelReduction
import Langlands.Correspondence.Laumon.MonodromyLatticeEulerCharacteristic

/-!
# The finite locally constant model of the reduction of a stable lattice

This module proves `LatticeReductionModelStatement` by applying
`latticeReductionModelReduction` to `monodromyLatticeEulerCharacteristic`, the proof of the
compact-support Euler characteristic comparison `MonodromyLatticeEulerCharacteristicStatement`.

## Main results

* `latticeReductionModelStatement : LatticeReductionModelStatement`.
-/

universe u

namespace Langlands.Henniart.Laumon

/-- **The finite locally constant model of the reduction of a stable lattice.** Let `F` be a
lisse `ℓ`-adic sheaf on a nonempty open `U` of a smooth integral curve over a finite field `k`,
with `ℓ ≠ char k`. Suppose in a basis the generic monodromy of `F` acts by matrices `A g` over
the ring of integers `𝒪_E` of a finite extension `E` of `ℚ_ℓ` in `ℚ̄_ℓ`. For every ring
homomorphism `φ : 𝒪_E → Λ` to a finite field, there is a finite locally constant étale sheaf `G`
of `Λ`-modules on `U` with a basis of its generic Galois module in which `g` acts by
`(A g).map φ`. The Euler characteristics with compact support satisfy
`χ_c(U_k̄, G) = χ_c(U_k̄, F)`. -/
theorem latticeReductionModelStatement : LatticeReductionModelStatement.{u} :=
  latticeReductionModelReduction monodromyLatticeEulerCharacteristic

end Langlands.Henniart.Laumon

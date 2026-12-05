import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.LisseTorsionModelReduction
import Langlands.Correspondence.Laumon.LisseLatticeReductionProof
import Langlands.Correspondence.Laumon.LatticeReductionRank
import Langlands.Correspondence.Laumon.LatticeReductionSwanProof
import Langlands.Correspondence.Laumon.LatticeReductionEulerCharacteristicReduction
import Langlands.Correspondence.Laumon.FiniteLocallyConstantGenericIsoProof
import Langlands.Correspondence.Laumon.LatticeReductionModelProof

/-!
# The finite coefficient model of a lisse `ℓ`-adic sheaf on a curve

This module proves `LisseTorsionModelStatement` by applying `lisseTorsionModelReduction` to the
proofs of its four inputs about lattice reductions: existence (`lisseLatticeReduction`), rank
(`latticeReductionRank`), Swan conductors (`latticeReductionSwan`) and compact-support Euler
characteristic. The Euler characteristic input is obtained from
`latticeReductionEulerCharacteristicReduction`, applied to `finiteLocallyConstantGenericIso` and
`latticeReductionModelStatement`.

## Main results

* `lisseTorsionModel : LisseTorsionModelStatement`.
-/

universe u

namespace Langlands.Henniart.Laumon

/-- **A finite coefficient model of a lisse sheaf** (the comparison of coefficients for passing
from the finite coefficient formula of Raynaud 1965, §3, Théorème 1, p. 133, to the `ℓ`-adic
formula of Laumon 1987, Théorème (2.2.1.2), p. 156; Raynaud 1965, §4, pp. 135–136, reduces
modulo `ℓ` only for constant coefficients on a projective Galois cover). Let `X` be a smooth integral curve over a finite field `k`, `ℓ ≠ char k` a prime and
`U ⊆ X` a nonempty open.

1. For every lisse `ℓ`-adic sheaf `F` on `U` there are a finite field `Λ` of characteristic `ℓ`
   and a finite locally constant étale sheaf `F₀` of `Λ`-modules on `U` with `rank F₀ = rank F`,
   `χ_c(U_k̄, F₀) = χ_c(U_k̄, F)` and `sw(F₀) = sw(F)` at every completion choice at a point of `X`.
2. For every finite field `Λ` of characteristic `ℓ`, `χ_c(U_k̄, Λ) = χ_c(U_k̄, ℚ̄_ℓ)`. -/
theorem lisseTorsionModel : LisseTorsionModelStatement.{u} :=
  lisseTorsionModelReduction lisseLatticeReduction latticeReductionRank latticeReductionSwan
    (latticeReductionEulerCharacteristicReduction finiteLocallyConstantGenericIso
      latticeReductionModelStatement)

end Langlands.Henniart.Laumon

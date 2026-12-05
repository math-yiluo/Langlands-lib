import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.CyclicGaloisCoverCompactEulerTwistReduction
import Langlands.Correspondence.Laumon.CyclicGaloisCoverLisseTwistProof
import Langlands.Correspondence.Laumon.FiniteLocallyConstantGenericIsoProof
import Langlands.Correspondence.Laumon.LatticeReductionEulerCharacteristicReduction
import Langlands.Correspondence.Laumon.LatticeReductionModelReduction
import Langlands.Correspondence.Laumon.MonodromyLatticeEulerCharacteristic

/-!
# Twisting a representation of a cyclic cover by an automorphism leaves `χ_c` unchanged

This module proves `CyclicGaloisCoverCompactEulerTwistStatement` (module
`Langlands.Correspondence.Laumon.TorsionCyclicGaloisCoverSteps`): for a connected finite étale
Galois cover `c` of a nonempty open `U` of a proper smooth curve over a finite field `k`, with
cyclic group `Q` of order prime to the characteristic of the finite coefficient field `Λ`, and an
automorphism `α` of `Q`, the sheaves attached by `c` to a finite-dimensional representation `M`
of `Q` and to its twist `M ∘ α` have the same compact-support Euler characteristic on `U_k̄`.

The proof composes results of the Library:

* `cyclicGaloisCoverCompactEulerTwistReduction` reduces the statement to
  `LatticeReductionEulerCharacteristicStatement` (a lattice reduction of a lisse `ℓ`-adic sheaf
  has the Euler characteristic of the sheaf) and `CyclicGaloisCoverLisseTwistStatement` (the
  same twist invariance for the lisse sheaves attached to characters of `Q`);
* `latticeReductionEulerCharacteristicReduction` derives the first from the uniqueness statement
  `finiteLocallyConstantGenericIso` and `LatticeReductionModelStatement`, which
  `latticeReductionModelReduction` derives from `MonodromyLatticeEulerCharacteristicStatement`,
  proved as `monodromyLatticeEulerCharacteristic`;
* the second is `cyclicGaloisCoverLisseTwist`.
-/

universe u

namespace Langlands.Henniart.Laumon

/-- **Twist invariance of `χ_c` for a cyclic cover of order prime to `ℓ`.**
`cyclicGaloisCoverCompactEulerTwistReduction` applied to the lattice-reduction comparison
(obtained from `monodromyLatticeEulerCharacteristic` through `latticeReductionModelReduction`
and `latticeReductionEulerCharacteristicReduction` with `finiteLocallyConstantGenericIso`) and
to `cyclicGaloisCoverLisseTwist`. -/
theorem cyclicGaloisCoverCompactEulerTwist : CyclicGaloisCoverCompactEulerTwistStatement.{u} :=
  cyclicGaloisCoverCompactEulerTwistReduction
    (latticeReductionEulerCharacteristicReduction finiteLocallyConstantGenericIso
      (latticeReductionModelReduction monodromyLatticeEulerCharacteristic))
    cyclicGaloisCoverLisseTwist

end Langlands.Henniart.Laumon

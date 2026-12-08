import Langlands.Global.AdelicEisensteinImaginaryHolomorphyReduction
import Langlands.Global.AdelicEisensteinJointRootHyperplaneProof
import Langlands.Global.AdelicIwasawaCompatibleMeasureProof
import Langlands.Global.BoundedWavePacketReduction
import Langlands.Global.InducedInnerProductSesquilinearProof
import Langlands.Global.LocalWavePacketNormBoundProof

/-! # Holomorphy of Eisenstein series on the imaginary axis

`eisensteinImaginaryAxisHolomorphy` proves `EisensteinImaginaryAxisHolomorphyStatement`
(Lapid 2011, Proposition 6): the Eisenstein series of a square-integrable automorphic form
`φ ∈ A^2_P` is holomorphic on the imaginary axis `i𝔞_P^*`. The proof applies the reduction
`ImaginaryAxis.eisensteinImaginaryAxisHolomorphy_of_premises` to the Library proofs of the joint
root-hyperplane form of Eisenstein series, of the bound (19) of Lapid's Lemma 10 for bounded
measurable coefficients (obtained from the bound for smooth coefficients) and of the existence
of an Iwasawa-compatible Haar measure. -/

set_option autoImplicit false

namespace Langlands.Global

/-- **Lapid 2011, Proposition 6.** For `φ ∈ A^2_P`, every meromorphic family `(E, D)` that
agrees with the Eisenstein series `λ ↦ E(φ, λ)` on a range of regular parameters agrees on
`D ∩ D'` with a meromorphic family `(E', D')` whose domain of holomorphy `D'` contains
`i𝔞_P^*`. -/
theorem eisensteinImaginaryAxisHolomorphy : EisensteinImaginaryAxisHolomorphyStatement :=
  ImaginaryAxis.eisensteinImaginaryAxisHolomorphy_of_premises eisensteinJointRootHyperplane
    (boundedWavePacketNormBound_of_local localWavePacketNormBound inducedInnerProductSesquilinear)
    iwasawaCompatibleMeasureExistence

end Langlands.Global

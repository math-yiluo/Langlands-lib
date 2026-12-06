import Langlands.BaseChange.CuspidalSigmaLiftStructureFromSelfPair
import Langlands.BaseChange.DiscreteSeriesSigmaLiftProof
import Langlands.BaseChange.SigmaDiscreteSeriesOrbitDecompositionProof
import Langlands.BaseChange.SigmaLiftSelfPairLFactor
import Langlands.BaseChange.SigmaLiftUniqueness

namespace Langlands.BaseChange

universe u v uV uW

/-- Let `F` be a nonarchimedean local field of characteristic zero and `E/F` a cyclic extension
of degree `l`, a nonarchimedean local field with its `F`-module topology. For `n > 0`, an
irreducible admissible σ-lift of an irreducible supercuspidal representation `π` of `GL_n(F)`
is the product of the Galois conjugates of one irreducible supercuspidal representation of
`GL_{n₁}(E)`, where `s * n₁ = n` and `s ∣ l`. Here `s` is the order of the stabilizer of `π` in
`K(E/F)`, the group of complex characters of `Fˣ` trivial on `N_{E/F}(Eˣ)`, acting by
determinant twists (Henniart–Lemaire II.4.12, Proposition). -/
theorem cuspidalSigmaLiftStructure : CuspidalSigmaLiftStructureStatement.{u, v, uV, uW} :=
  cuspidalSigmaLiftStructure_from_selfPair
    discreteSeriesSigmaLift.{u, v, uV, uW}
    sigmaLiftUniqueness.{u, v, uV, uW, uW}
    sigmaDiscreteSeriesOrbitDecomposition.{u, v, uW}
    sigmaLiftSelfPairLFactor.{u, v, uV, uW}

end Langlands.BaseChange

import Langlands.Endoscopy.LocalDuality.InnerFormH1FiniteReduction
import Langlands.Endoscopy.LocalDuality.InnerFormTorusNormalizerSplit
import Langlands.Endoscopy.LocalDuality.InnerFormStableTorusSplit
import Langlands.Endoscopy.LocalDuality.BorelSerreTwist
import Langlands.Endoscopy.LocalDuality.TwistedFormStableTorus
import Langlands.Endoscopy.LocalDuality.TorusPointsStructureSplit
import Langlands.GroupScheme.Absolute.MaximalTorusPointsConjugacy
import Langlands.GroupScheme.Absolute.CartanPointsDecomposition
import Langlands.GroupScheme.Absolute.TorusWeylPointsFinite
import Langlands.GroupScheme.Absolute.TorusRationalPointsDivisible

/-! # Borel–Serre for inner forms over local fields of characteristic 0

Finiteness of `H¹` of the inner form of an affine algebraic group `G` defined by a map
`c : Γ → G(K)` with central defect, over a finite extension `F` of `ℚ_p`, over `ℝ` or over `ℂ`
(J.-P. Serre, *Galois cohomology*, III §4.3, Theorem 4; Platonov–Rapinchuk, Theorem 6.14).
-/

namespace Langlands.Endoscopy.LocalDuality

universe u

/-- `InnerFormH1FiniteStatement`: the reduction to a torus normalizer
(`innerFormH1FiniteReduction`), applied to the torus normalizer obtained from a stable maximal
torus (`innerFormTorusNormalizerSplit`). The stable maximal torus comes from the inner form defined
by the cocycle (`innerFormTwist`, `twistedFormStableTorus`), and the structure of maximal tori on
points over the algebraic closure comes from conjugacy of maximal tori, the Cartan decomposition,
finiteness of the Weyl group on points and divisibility of torus points. -/
theorem innerFormH1Finite : InnerFormH1FiniteStatement.{u} :=
  innerFormH1FiniteReduction
    (innerFormTorusNormalizerSplit
      (innerFormStableTorusSplit innerFormTwist twistedFormStableTorus)
      (torusPointsStructureSplit Langlands.GroupScheme.maximalTorusPointsConjugacy
        Langlands.GroupScheme.cartanPointsDecomposition
        Langlands.GroupScheme.torusWeylPointsFinite
        Langlands.GroupScheme.torusRationalPointsDivisible))

end Langlands.Endoscopy.LocalDuality

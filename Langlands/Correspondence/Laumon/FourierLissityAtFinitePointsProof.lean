import Langlands.Correspondence.Laumon.FourierLissityReduction
import Langlands.Correspondence.Laumon.PerverseInfinityDegreeReduction
import Langlands.Correspondence.Laumon.SwanOneTensorProof
import Langlands.Correspondence.Laumon.CurvePerverseLissity
import Langlands.Correspondence.Laumon.ClosedStalkVanishingProof
import Langlands.Correspondence.Laumon.InfinityMonodromyRankProof
import Langlands.Correspondence.Laumon.InfinitySlopeBaseChangeProof
import Langlands.Correspondence.Laumon.InfinityKernelLineProof
import Langlands.Correspondence.Laumon.FourierLocalRankProof

/-!
# Lissity of the arithmetic Fourier transform at the closed points of the dual line

Laumon 1987, Corollaire (2.3.1.2), p. 159. This module proves
`FourierLissityAtFinitePointsStatement`: for a nontrivial additive character `ψ` and a bounded
constructible complex `K` on `A` with perverse Weil realization, the transform `K' = FTψ(K)` is
lisse at the closed point under a rational point `a₁ ≠ 0` of `A'_{k₁}` if and only if the
slope-one summand `V_1` of the local monodromy at `∞` of `𝓗⁻¹K_{k₁}` vanishes or
`(V_1 ⊗ Lψ∘Tr(a₁ x))^{G^{1-ε}} = 0` for some `ε ∈ [0, 1/r(V_1)[`, and `K'` is lisse at the origin
if and only if the local monodromy at `∞` of `𝓗⁻¹K` has no slope `< 1`.

The module `Langlands.Correspondence.Laumon.FourierLissityReduction` proves the statement from
`CurvePerverseLissityStatement`, `FourierLocalRankStatement`, `SwanOneTensorStatement`,
`PerverseInfinityDegreeStatement`, `InfinitySlopeBaseChangeStatement` and
`InfinityKernelLineStatement` (`fourierLissityAtFinitePoints_of_conductorFormulas`), and the module
`Langlands.Correspondence.Laumon.PerverseInfinityDegreeReduction` proves
`PerverseInfinityDegreeStatement` from `ClosedStalkVanishingStatement` and
`InfinityMonodromyRankStatement` (`perverseInfinityDegree_of_inputs`). All these inputs are proved
in the Library.
-/

universe u

namespace Langlands.Henniart.Laumon

/-- **Lissity of the Fourier transform at the closed points of the dual line** (Laumon 1987,
Corollaire (2.3.1.2), p. 159). `FourierLissityAtFinitePointsStatement` holds. -/
theorem fourierLissityAtFinitePoints : FourierLissityAtFinitePointsStatement.{u} :=
  fourierLissityAtFinitePoints_of_conductorFormulas curvePerverseLissity fourierLocalRank swanOneTensor
    (perverseInfinityDegree_of_inputs closedStalkVanishing infinityMonodromyRank)
    infinitySlopeBaseChange infinityKernelLine

end Langlands.Henniart.Laumon

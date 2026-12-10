import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalCuspidalCompactIwasawaFinitenessReduction
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalIwasawaCompactExistenceProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalCuspidalFixedCoefficientLiftingProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalCuspidalCentralProjectionFiniteProof

/-! # Finite dimensionality of the fixed-character discrete-series coefficient span

The proof of `RationalFixedCoefficientFinitenessStatement`: for a connected reductive group `G`
over a nonarchimedean local field `F`, a compact open subgroup `H` of `G(F)` and a continuous
unitary character `χ` of the split centre `A_G(F)` trivial on `A_G(F) ∩ H`, the span of the
`H`-bi-invariant coefficients of the discrete-series classes with central character `χ` is
finite dimensional (the consequence of Waldspurger's Proposition VIII.4.1 and Theorem VIII.4.2
used in VIII.5).
-/

universe u uV

namespace Langlands.HarishChandraSchwartz

/-- **Finite dimensionality of the fixed-character coefficient span**: the proposition
`RationalFixedCoefficientFinitenessStatement` holds. -/
theorem rationalFixedCoefficientFiniteness :
    RationalFixedCoefficientFinitenessStatement.{u, uV} :=
  rationalCuspidalCompactIwasawaFinitenessReduction rationalIwasawaCompactExistence
    rationalCuspidalCentralProjectionFinite rationalCuspidalFixedCoefficientLifting

end Langlands.HarishChandraSchwartz

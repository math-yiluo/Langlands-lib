import Langlands.Correspondence.Laumon.CurveAutomorphismGraphPointLocalTermProportionalReduction
import Langlands.Correspondence.Laumon.CurveEndomorphismGraphPointLocalTermProof

/-!
# The local term of a curve automorphism at one fixed point

The proportionality of local terms at an isolated fixed point, with a factor independent of the
endomorphism, together with the normalization of that factor by the graph of a constant
endomorphism, gives the one-point local term formula for automorphisms of curves.
-/

universe u

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

/-- **The local term of an automorphism of a curve at one fixed point is its intersection
multiplicity** (the case of a single fixed point in Raynaud 1965, §4, p. 136, the remark after
formula (4); the `ℚ̄_ℓ` analogue of SGA 5, Exposé III, (4.12.1) for the graph of the
automorphism and the diagonal). The local term of the trace class of the graph correspondence of
`σ ≠ 1`, with constant coefficients `ℚ̄_ℓ` and their canonical coefficient map, on an open and
closed one-point part `B` of the fixed locus that is proper over `k`, is the length of the local
ring of `B`. -/
theorem curveAutomorphismGraphPointLocalTerm :
    CurveAutomorphismGraphPointLocalTermStatement.{u} :=
  curveAutomorphismGraphPointLocalTermProportionalReduction
    curveEndomorphismGraphPointLocalTermProportional

end Langlands.Henniart.Laumon

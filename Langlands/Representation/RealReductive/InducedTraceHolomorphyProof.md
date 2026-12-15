# Entire traces of normalized induction

`Langlands.RealReductive.inducedTraceHolomorphy` proves
`InducedTraceHolomorphyStatement` for a real reductive group of inner type.
For each parabolic pair and each irreducible unitary representation of its
zero Levi, the theorem supplies two differentiable functions with pointwise
`HasTraceOn` witnesses. Both assertions allow arbitrary smooth tests of the
specified support and covariance. Neither requires $K$-finiteness.

## Ordinary tests

The starting point is the compact picture in Knapp, *Representation Theory
of Semisimple Groups* (1986), §VII.1, printed p. 169, and Clozel and Delorme,
*Le théorème de Paley–Wiener invariant pour les groupes de Lie réductifs.
II* (1990), §1.3, printed p. 198. The holomorphy argument here combines
this description with uniform control of finite diagonal sums, motivated
by Knapp's trace estimate (10.1)–(10.2), printed pp. 334–335.
`InducedExponentCoefficients` derives the exponential multiplier from the
Iwasawa height. `UniformInducedTraceBound` obtains uniform estimates by
compact averaging and Dixmier–Malliavin factorization. The latter module
also proves the holomorphic limit argument. These estimates work on the
full prescribed maximal compact subgroup.

`InducedTrace.ordinary` transports the given Haar measure on the top
subgroup to $G$ along the continuous multiplicative equivalence with
underlying map the inclusion. Use the operator trace from
`InducedTrace.common_trace` for that measure as a function of the full
exponent. The measurable embedding formula for integration gives both
integrability and equality of the vector integrals with those using the
original measure (`trace_top`). `HasTraceOn.of_linearIsometryEquiv`
transfers each witness through the isometry identifying the fixed space
with the induced space at the given exponent. This retains the supplied
Borel structure on the top subgroup.

## Covariant tests

`InducedTraceSplitTransfer` applies split averaging to pass from the
ordinary assertion to the prescribed measure on the zero group. The
parameter is $\nu_0+\eta$ with $\eta$ vanishing on the central split Lie
algebra. Thus the split action stays equal to the inverse of the prescribed
character. One ordinary lift of the covariant test suffices throughout this
affine family. Composing its entire trace with the affine inclusion gives
the desired differentiable function, and the split averaging identity
gives the trace witness for each $\eta$.

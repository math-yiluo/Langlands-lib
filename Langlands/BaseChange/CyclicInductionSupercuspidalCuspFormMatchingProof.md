# Matching cusp forms for cyclic induction of a supercuspidal representation

`Langlands.BaseChange.cyclicInductionSupercuspidalCuspFormMatching` proves
`CyclicInductionSupercuspidalCuspFormMatchingStatement`. Let \(E/F\) be cyclic of
degree \(d\), and let \(\tau\) be the given irreducible supercuspidal representation
of \(H=\mathrm{GL}_m(E)\) with trivial Galois stabilizer. For any Haar measures on
\(G=\mathrm{GL}_{md}(F)\) and \(H\), the theorem gives matching cusp forms
\(\varphi,f\) on these groups. The trace of \(f\) on \(\tau\) and on every Galois
conjugate is the same nonzero number. The argument allows ramification.

## Obtaining the lift

The proof supplies the two inputs of `cyclicInductionSupercuspidalCuspFormMatchingFromLift`.
It chooses the universe of the auxiliary lift space to be that of the space of
\(\tau\), leaving the three universes of the statement independent.

For existence, `cyclicInductionDiscreteSeriesFibreTraceFromFundamentalLemma`
uses the fundamental lemma at the auxiliary places. The resulting fibre trace
identity gives the spectral comparison. Galois invariance and nonvanishing of the
discrete-series trace then give the global comparison via
`cyclicInductionDiscreteSeriesGlobalComparisonFromSpectral`. Regular transfer
of a test with nonzero trace forces the comparison constant to be nonzero.
`cyclicInductionDiscreteSeriesLiftFromGlobalComparison` thus gives a unitarizable
generic \(\kappa\)-lift for square-integrable input. For the second input,
`cyclicInductionKappaLiftSupercuspidal` gives supercuspidality of the lift
when the input is supercuspidal with trivial Galois stabilizer. These are the
uses of Henniart–Herb (1995), Theorem 8.1 (A)(i) and Proposition 5.5 with
\(d_1=1\), respectively.

## Coefficients and traces

The [matching reduction](CyclicInductionSupercuspidalCuspFormMatchingReduction.md)
twists \(\tau\) by \(|\det|_E^t\) to make it unitary and hence square-integrable
modulo the centre. This preserves its Galois stabilizer. Write \(A,c\) for the
intertwiner and nonzero constant of the lift of this twist. On \(G\) the proof
uses a coefficient of the lift involving \(A\). On \(H\) it sums coefficients
of the conjugates of the twist, scaled by \(\overline c\). Formal degrees for
the chosen measures normalize the coefficients. Restricting them to the
determinant window gives Schwartz–Bruhat functions with vanishing constant terms.

At regular elliptic elements `IsKappaLift.ellipticCharacter_of_localTests`
applies the lift relation to localized matching tests near the element and its
Galois conjugates. The resulting character identity gives matching orbital
integrals by the weighted coefficient formula proved by Schur smearing.
The centralizer window volumes agree under restriction of scalars and cancel.
At the remaining regular semisimple elements both integrals vanish by cuspidality.

Schur orthogonality kills the off-diagonal traces since the conjugates are
pairwise inequivalent and agree on the chosen scalar powers. Each diagonal
trace is \(\overline c\). Multiplying both tests by the corresponding
\(|\det|^t\) preserves matching by \(|N_{E/F}x|_F=|x|_E\). On \(H\) this moves
the twist from the representation to the test, giving the asserted traces
for the original \(\tau\) and its conjugates.

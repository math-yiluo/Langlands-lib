# Interpolating traces by regular elliptic tests

The second auxiliary place in the [trace comparison](KPTraceComparisonStatement.md)
has a singular vanishing condition. The [ordinary pseudo-coefficients](KPFixedCentrePseudoTests.md)
satisfy a condition on regular nonelliptic orbital integrals. This module
explains how to reproduce their traces on any finite list with a function
supported on the regular elliptic set. This is a local step towards the
use of pseudo-coefficients in Flicker and Kazhdan, *Metaplectic correspondence*
(1986), §28, p. 105.

## Finite lists

`exists_kpEllipticTest_sameTraces` takes a finite family of irreducible
admissible representations of $\mathrm{GL}_r(F)$, for $r>0$ and $F$ a
nonarchimedean local field of characteristic zero. Map a Schwartz–Bruhat
function to its vector of traces. If the vector of the given function were
outside the image of the subspace of elliptic-supported functions, a linear
functional would vanish on this image and be nonzero on that vector.
Expressing the functional in coordinates gives a linear combination of
traces. By [elliptic trace determination](../../BaseChange/EllipticTraceDetermination.md)
it vanishes on the given function, a contradiction. The hypothesis on
orbital integrals applies because compatible quotient measures are regular
and right invariant.

`IsKPAuxiliaryPseudoFamily.elliptic_on_finset` gives a regular elliptic
test with the same equivalence indicator as a chosen pseudo-coefficient on
any finite subfamily. The test can depend on that subfamily.

## A weighted sum

`HasFiniteKPTraceTypes` means that all indices with nonzero weight are
represented up to equivalence by a finite list. Repetitions are unrestricted.
`hasSum_of_kpEllipticTests` assumes this condition and an identity of sums
for all elliptic-supported tests. Add the source to the finite list and
interpolate there. Invariance of trace under equivalence gives equality
term by term with the original weighted sum, so the identity extends to
all tests with vanishing regular nonelliptic orbital integrals. No finiteness
of types in an automorphic family is asserted here.

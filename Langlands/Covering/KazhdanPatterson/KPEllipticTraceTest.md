# Translated powers of compact characters detecting elliptic orbits

`KPEllipticTraceTestStatement` concerns a regular elliptic element $q$ of
$\mathrm{GL}_{m+1}(F)$ over a nonarchimedean local field of characteristic zero.
For any positive integer $n$ and any neighborhood of $q$, there is a test
supported in the neighborhood with strictly positive orbital integral at $q$
for all compatible Haar and quotient measures. The test has the special form
`EllipticTrace.IsTranslatedPower`. It is the left translate of $l$ by an element
of the group, where $f$ and $l$ are characters of the same compact open subgroup
$H$ of the Iwahori radical, extended by zero. On $H$ one has $l=f^n$.
Both functions have vanishing constant terms after arbitrary two-sided translation.

This is a local construction for retaining a compact character while cutting down
orbital support. `kpEllipticTraceTest` applies `kpEllipticTraceCharacter` in the
neighborhood pulled back by left multiplication by $q$. Truncation to the clopen
subgroup gives the two tests. The integrals over unipotent radicals converge by
closed embedding and compact support. Translating by an element whose conjugate
lies in $H$ and has nontrivial character value multiplies the integral by that
value. The witnesses for the power also work for the original character.

On the orbit, $q^{-1}z^{-1}qz$ satisfies the trace condition by cyclic invariance.
Consequently the translate of $l$ agrees there with the characteristic function
of $qH$. The proof identifies the two integrands on the centralizer quotient and
uses `BaseChange.orbitalIntegralPositivity` for the latter function.

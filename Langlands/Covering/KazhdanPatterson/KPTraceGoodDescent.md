# Descent of good regular elliptic classes

`WeilHilbertSymbol.exists_rational_central_mul_pow_of_good` derives the
rational factorization used in the good-class argument of Flicker and
Kazhdan, *Metaplectic correspondence* (1986), §3, **assuming** the local
`KPGoodRegularSupportStatement`. For a homomorphic rational splitting
$\sigma$ and regular elliptic $g$ with good lift, it produces $a\in K^\times$
and $x\in\mathrm{GL}_r(K)$ with $g=aI x^n$, $x^n$ regular elliptic,
$\sigma(aI)$ central in the adelic cover and
$\sigma(g)=\sigma(aI)\sigma(x)^n$.

First, `RestrictedProductCocycleData.exists_good_local_factor` separates a
place from a lift in a restricted product extension. The other factor
commutes with every element inserted at that place. For a local element
centralizing the projected component, its insertion centralizes the global
projection, so goodness gives commutation upstairs. Cancelling the other
factor and using injectivity of insertion gives local goodness.

`kpTraceTwistedEquiv` passes from a finite factor to the twisted local cover
through the common finite-place cover. It preserves the projected matrix,
so the good element projects to the base change of $g$. Separability is
preserved under this base change. The local hypothesis then gives a
central multiple of a power. The torus formula and the Hilbert pairing
radical identify the projected central factor as a scalar in
`kpTraceCentralScalars`. Finally the equivalence of the two models of the
finite completion fixes the embedded rational entries and preserves this
scalar condition. The resulting decomposition at every finite place
suffices for `exists_rational_central_mul_pow_of_eventually`.

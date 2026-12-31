# Testing a projective class on coinvariant homology

This internal argument combines `VoganProjectiveClass`, `VoganPairCoinvariants`
and `VoganChainHomology`. It is motivated by the comparison of summands in
Vogan, *Representations of Real Reductive Lie Groups* (1981), Theorem 6.6.15,
printed pp. 420–421. The intended ideal is the nilradical inside a parabolic
pair. The result also applies to an arbitrary stable ideal $U$ of a pair.

For a test resolution $E$ of $T$, `coinvariantComplex` has terms $E_m/U E_m$
and differentials induced by those of $E$. On representatives the composite
of successive differentials vanishes by exactness of $E$. We make no exactness
assumption on the quotient complex. If every $E_m$ satisfies the projective
lifting test in its own universe, `StableIdeal.lift` proves `LiftsDifferentials`
for this complex since the term in degree $m+1$ is annihilated by $U$.

Let $U$ act trivially on $C$. A cocycle $f:E_n\to C$ outside the Hom boundaries
descends to a cocycle on the quotient complex. A primitive for it in positive
degree would pull back along the projection in degree $n-1$ to a primitive
for $f$. In degree zero vanishing after descent would force $f=0$. This proves
`HasNonzeroClassTo.coinvariant`.

Assume the indicated projectivity. Suppose for each $m<n$ a chain endomorphism
of the quotient complex sends $m$-cycles to boundaries and fixes, by
precomposition, every pair map from its degree $n$ term to $C$.
`HasNonzeroClassTo.homology` applies `onHomology_ne_zero` to the descended
cocycle to obtain a nonzero pair map from degree $n$ homology to $C$.

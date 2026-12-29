# Orbital integrals beyond the Hecke space

Arthur, *A stable trace formula. I. General expansions*, §1, pp. 16–19,
describes equivariant orbital integrals, the choice of measure and
their place in the space of invariant distributions. The estimate in
`OrbitalRegularityStatement` is a consequence for a lift whose measure
has already been normalized on a test space. It permits evaluation on
component functions arising before compact averaging.

Fix an orbital class $c$, a point $x$ of the height component $j$, a
right invariant quotient measure $m$ and a nonzero complex ratio $a$.
Assume `D.OrbitalRatio c m a`. Thus $x$ represents $c$, the quotient
integrals converge absolutely on the given tests, and they equal $a$
times the chosen orbital basis vector there. Assume that the tests are
smooth and compactly supported modulo the center, and are pointwise
dense in the space of such tests satisfying the inverse central law
(`ApproximatesSmooth`).

For every compact subset $K$ of the height component there is a real
$B\geq 0$ with the following property. Let $b$ be continuous, satisfy
the same central law, and have nonzero locus contained in the central
translates of $K$. Its orbital integral converges absolutely. For every
$r\geq 0$ bounding $|b|$ on $K$,
$$
  |m.\mathrm{eval}(b)| \leq r B .
$$
The constant is uniform over these functions. A finite family of
integrable tests dominating the unit bound on $K$ gives the estimate
by central equivariance.

In particular every `RegularPart` function has a convergent integral,
unchanged by conjugation by an element of the height component. On
each complex subspace of regular component functions these integrals
are the values of a linear functional. This concerns orbital integrals
themselves and makes no order zero assertion for their derivatives.

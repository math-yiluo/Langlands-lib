# Rational twisted orbits with separable norm

Let $A$ be a complete finite-dimensional normed algebra over a complete,
nontrivially normed field $F$ of characteristic zero. Let $\theta$ be a
topological group automorphism of $A^\times$ with $\theta^2=1$. Write
$N(x)=x\theta(x)$. For any separable polynomial $p\in F[t]$, put

$$
 V_p=\{x\in A^\times\mid p(N(x))=0\}.
$$

`TwistedNormClosedStatement` says that for $x\in V_p$ the orbit
$\{g^{-1}x\theta(g)\mid g\in A^\times\}$ is closed in $A^\times$.
Moreover every sufficiently near $y$ in $V_p$ belongs to this orbit.
This is a local result over $F$. Several rational twisted orbits can lie
in the same norm fiber.

The assertion applies to orbital sums in charts on a
matrix group when the twisted norms have separable characteristic
polynomials, by Cayley–Hamilton. Its ordinary conjugacy input is the local
section for a separable polynomial in
[SeparableOrbitalPoint](../../HarmonicAnalysis/UnitConjugation/SeparableOrbitalPoint.md).
The extra twisted step uses the local inverse of squaring at $1$, as in
[SkewOrbitClosedProof](SkewOrbitClosedProof.md). After identifying two
nearby norms by ordinary conjugation, a square root of the discrepancy
between the points supplies a twisted conjugator. This argument requires
no extension of $\theta$ to an algebra map.

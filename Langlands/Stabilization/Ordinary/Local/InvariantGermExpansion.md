# The ordinary top germ from support and lower expansions

`InvariantGermExpansionStatement` gives a sufficient condition for the
ordinary expansion used in Arthur, *A stable trace formula III*, §3,
(3.3), p. 30. The construction uses the subtraction in (2.1) of *The
invariant trace formula I. Local theory*, §2, p. 332, and the idea of
interpolating the remainder on local tests from *The local behaviour of
weighted orbital integrals*, §9, pp. 268–270. Proposition 9.1 there and
(2.5) on p. 334 of the former paper work modulo orbital integrals on the
source Levi. For the exact expansion attributed to [A11] in (3.3), the
ordinary diagonal must be retained. Here the lower expansions are assumed
as exact identities near the centre, with a separate neighbourhood for
each test.

## Hypotheses

Use a characteristic-zero nonarchimedean local field, a Levi $M$ of $X$,
and the fixed source measures, character and square-root discriminant
normalization of `Source.normalized`. The ordinary case has identity twist
and trivial character. Write $D,U$ for `GermCentre` data on $M,X$ and
$N$ for `D.near (equisingularSupport L)`. Thus the input distributions
are restricted to the equisingular subspace near the source parameter.
The ambient local test quotient at $U.c$ is finite dimensional by the
centre data. These parameters describe stable semisimple fibres and the
tests are in the ordinary orbital quotient.

Use the notation of [InvariantGermRecursion](InvariantGermRecursion.md)
for the raw row $J$, invariant row $I$, proper rows $J_k,I_k$ and linear
germ representatives $u_k$. Assume `LowerGermRecursion` on the almost
compact tests arising in the definition of $I$.

`WeightedParameterSupport` asks for a map $b$ of parameter spaces which
commutes with the Levi chart on points, is continuous at $D.c$ and sends
$D.c$ to $U.c$. For each clopen neighbourhood $V$ of $D.c$ and geometric
$x$ supported over $V$, the raw value $J(x)(f)$ must vanish if $f$ is zero
on the full inverse image of $b(V)$. Support here means annihilation of
compact tests zero on the indicated set of points. Impose the same
condition on each $J_k$ at a centre $T_k$ mapping to $U$. Require
$u_k x$ to belong to `T_k.distributions` eventually along $N$.

## Conclusion

Set $R=\sum_k I_k\circ u_k$ and let $g$ be the linear Shalika projection
of $I-R$ to the distributions at $U.c$. For each compact test $f$ the
following identities hold eventually along $N$ on geometric inputs.

$$ J(x)(f) = g(x)([f]) + \sum_k J_k(u_k x)(f), \qquad
 I(x)([f]) = g(x)([f]) + R(x)([f]). $$

The invariant identity holds on every quotient test. The neighbourhood
may depend on the test. For the same proper terms, every supported top map
satisfying either expansion agrees with $g$ as a germ of distributions,
with one neighbourhood for all tests. If $R$ agrees as a distribution germ
with $I\circ D.\mathrm{ordinary}+P$, one obtains `D.Expansion` with this
ordinary diagonal and middle term $P$. This result leaves the support,
lower identities and identification of the proper terms as inputs.
It uses no stabilization assertion.

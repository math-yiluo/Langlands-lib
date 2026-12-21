# Proof of the compact coefficient criterion

The criterion concerns the specialization of meromorphic operator families
in the proof of Theorem 6.5.1 of AGIKMS, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, pp. 114–116.

`MainDiagram.compactCoefficients` uses the finite orbit of a smooth section
$f$ under the compact open subgroup $K$. Number the orbit and choose a
representative $k_i$ of each translate. Compact charts commute with $K$.
Consequently the value of the output section at $k$ is obtained by applying
the intertwiner to the chart of the translate by $k$ and evaluating at the
identity. Only the orbit index matters. The output chart preserves the
restriction to $K$.

Restriction to $K$ at the reference parameter is injective by the compact
picture equivalence. Compose the given linear test with a linear left
inverse of restriction and pull back along the map from $K$ to the orbit
indices. This gives a linear form on a finite product of the target inducing
space. Precomposing with the individual coordinate injections gives the
forms in the formula, since a tuple is the sum of its single-coordinate
tuples.

For each arrow sum the corresponding entire numerators. Away from zeros of
the common denominator, their sum divided by the denominator gives the chart
coefficient. The analytic identity theorem excludes zeros accumulating
at any point. The quotient is therefore meromorphic everywhere, even with
arbitrary values assigned at the zeros, and continuous wherever the
denominator is nonzero. In the bottom composite absorb the left inclusion
into the input section. In the maximal composite absorb the right inclusion
into the output test. These operations use the compact chart identities for
the two inclusions. Intersect the two punctured neighborhoods on which the
denominators are nonzero to obtain simultaneous continuity for all tests.

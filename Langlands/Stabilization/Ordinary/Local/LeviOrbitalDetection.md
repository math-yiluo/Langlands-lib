# Detection of Levi orbital germs on the ambient strongly regular locus

Let $v$ be a place of a number field. Take local test data $H$ with
components $M_i$ and a morphism $j_i:M_i\to G_i$ for each component.
Require `IsLeviIn` for each morphism, so that $M_i$ is a rational Levi
in a parabolic of $G_i$. Assume convergence and coherence of the orbital
measures as in `LocalTestData.Measures`.

Write $p$ for any map from the disjoint union of the strongly regular
$M_i$-points to a topological space $Y$, continuous on each component.
Let $R$ consist of the indices $(i,x)$ for which $j_i(x)$ is strongly
regular in $G_i$. For every $c\in Y$, `LeviOrbitalDetectionStatement`
asserts the following implication for each invariant orbital quotient test.
If its evaluations vanish on $R$ over a neighborhood of $c$, they vanish
on all indices over some neighborhood of $c$. The implication holds also
for the stable quotient, for every choice of the rational orbit
representatives in each stable class.

This is an auxiliary result for the use of strongly $G$-regular points
in the germ comparisons of Arthur, *A stable trace formula III*, §3,
(3.4) and (3.7). It specializes `CentralOrbitalDetectionStatement` by
using the cocharacter description of a Levi and continuity of translated
orbital integrals. It supplies detection for `ShalikaCoordinatesStatement`.
Choosing a finite basis and a germ map for those coordinates remains
separate, as does the expansion of weighted integrals.

# A quotient measure on one orbit

In Waldspurger, *À propos du lemme fondamental pondéré tordu*, §4.4,
pp. 144–146, the integral on a centralizer quotient splits into integrals
on quotients of the simply connected group. The measure convention on p. 144
uses a common central factor on small neighborhoods. The comparison on p. 146
also enters the reference to that argument in §5.7, p. 157.
`QuotientChartStatement` isolates the measure calculation for one term.

Let $j:H\to G$ be a continuous homomorphism of second countable locally
compact Hausdorff groups, $T\subset G$ a closed subgroup, $a\in G$, and $S$
the closed stabilizer in $H$ of $Ta$ under right multiplication via $j$.
`IsStabilizer` spells this out elementwise. Give $G,H,T,S$ regular Haar
measures, right invariant also for $T,S$, and the two left quotients regular
compatible measures in the sense of `QuotientIntegration.IsCompatible`.
All spaces use Borel measurable structures.

`LocalProduct` requires compact open subgroups $K\subset G$, $V\subset H$
and a set $U\subset a^{-1}Ta$ containing the identity such that $K=Uj(V)$.
Only this inclusion is used of the central neighborhood $U$. For a single
positive finite $c$, the normalizations must satisfy
$$
 dg(K)=c\,dh(V),\qquad dt(T\cap aKa^{-1})=c\,ds(S\cap V).
$$
These are hypotheses on **group** Haar measures. Their verification for
particular integral models is separate from this analytic result.

Then $Sh\mapsto Ta j(h)$ is an open embedding and pushes the measure of
$S\backslash H$ to the restriction of the measure of $T\backslash G$ to the
image. Indeed the two compact open orbit masses are quotients of the two
pairs of volumes above. Their equality fixes the scalar in uniqueness of
invariant quotient measure. This argument allows several orbits and a
nontrivial kernel of $j$.

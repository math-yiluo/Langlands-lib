# Separating support cells on a coarser flag space

This is an auxiliary argument for the Jacquet filtration in AGIKMS,
*Local intertwining relations and co-tempered A-packets of classical groups*,
§4.3, pp. 84–86. It treats a situation in which the intertwiner can mix
values within a fiber of a map between flag spaces.

Let $P\le M$ be subgroups of $G$, let $\theta$ be a topological group
automorphism with $\theta(P)\le M$, and realize the representation space as
smooth induced sections for $P$ by a complex linear equivalence. For a
complex linear endomorphism $T$, `OrbitExchange.Coarse` asks that $Tx(g)$ vanish whenever $x(a)$ vanishes for all $a$ with
$M\theta(a)=Mg$. The groups and automorphism enter this condition through
the two projections of $P\backslash G$ to $M\backslash G$.

Assume now that $G$ is nonarchimedean and $P\backslash G$ is compact.
Then `Coarse.cutoff` cuts a section by the
pullback of a clopen set under the twisted projection. Its transform by $T$
is cut by the ordinary projection. This follows by applying the vanishing
condition to the cut section or to its difference from the original section,
according to the coset of the evaluation point.

For `Coarse.separate` and `Coarse.split`, assume also that $G$ is locally
compact and $M$ is closed. Suppose $x$ and $Tx$ are supported in the
initial unions of an ordered orbit filtration through indices $i$ and $j$,
respectively. Assume the orbits at $i$ and $j$ have disjoint images under
the twisted and ordinary projections, respectively. Outside the preceding
open unions the two supports are compact subsets of these orbits.
`Coarse.separate` separates their images by a
clopen set using finitely many compact clopen neighborhoods. If $z$ is the
resulting cutoff of $x$, then $x-z$ and $Tz$ belong to the respective
preceding steps.

For GL, `Columns.coarse_of_kernel` uses right translation and the intertwining
identity to reduce the vanishing condition to evaluation at the identity,
assuming $\theta(M)\subseteq M$. With an involutive operator and a stable
cut, `Columns.overlap_of_coarse` then applies `overlap_of_sections` to descend
the splitting to the Jacquet module. The kernel condition and the disjointness
of the two projected orbits are hypotheses here.

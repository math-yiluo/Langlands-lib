# A fixed finite outer sum for centralizer descent

`OuterQuotientStatement` is an integration lemma for the outer variable
in the descent of Arthur, *The local behaviour of weighted orbital
integrals*, §6, pp. 250–251, in the setting of the moving orbital
integrals of Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, II.1.5, pp. 194–196. It combines integration in stages
with the compact open coset decomposition of `QuotientCosetSum`. It
assumes a compact bound on the outer support and a fixed open level.
This module states the result without proof.

Fix a closed subgroup $H$ of $G$, compatible Haar and quotient measures
`O`, a compact open subgroup $K$ of $G$ and a compact set
$S\subset H\backslash G$. One can choose a finite set $T$ of elements of
$G$ with $Hg\in S$ such that the images $V_g=HgK$ in the quotient are
pairwise disjoint and cover $S$. Here $V_g$ may extend beyond $S$.
Indeed, these images are open and either coincide or are disjoint.

For this same $T$, take any closed subgroup $Z\le H$ and an identification
$e:D\simeq H$ carrying $A\le D$ onto $Z$. The structure `OuterMeasures`
requires that $e$ and its restriction identify the Haar measures used in
`O`, `R` on $Z\backslash G$ and `L` on $A\backslash D$. Thus $D$ can be
given in its own coordinates. For strongly measurable $F$ on
$Z\backslash G$ supported over $S$ and invariant under right translation
by $K$, put $F_g(Ax)=F(Z e(x)g)$. This is `outerFiber`. Its definition
uses a representative of $Ax$, and compatibility of the inclusions
ensures independence of that choice.

The statement asserts that $F$ is integrable if and only if every $F_g$
for $g\in T$ is integrable. In this case

$$
\int_{Z\backslash G}F\,d\nu_R
=\sum_{g\in T}\left(\int_{A\backslash D}F_g\,d\nu_L\right)\nu_O(V_g).
$$

Indeed, transport the inner quotient measure using `isCompatible_map_equiv`.
Over $V_g$ the fiber integrals for both $F$ and its norm are constant by
right $K$ invariance of $F$ and right invariance of the inner quotient
measure. Off the union of these sets the integrands vanish. Each $V_g$
has positive finite mass. Integration in stages for the norm gives the
integrability equivalence, and the complex integral follows from
`IsCompatible.integral_in_stages` and `integral_eq_sum_cosetImage`.

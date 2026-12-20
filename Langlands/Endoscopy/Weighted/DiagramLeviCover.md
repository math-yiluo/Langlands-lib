# The Lie algebra of a Levi in an ambient simply connected cover

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.2
(p. 148, final remark) and §5.4 (p. 152), uses the Levi with subscript
$\mathrm{sc}$ relative to the ambient group. The conjugating group for
$\Xi[y]$ is the full rational Levi. This page states the comparison needed
to put those orbits in the Lie algebra on which one takes the exponential.
It adapts the central translation of *L’endoscopie tordue n’est pas si tordue*, manuscript §3.8
(p. 36), to the choice of cover in the weighted setting.

Let $N$ be a split-torus centralizer in a connected reductive group $G$
over a field $F$ of characteristic zero. Write $C\to G$ for the simply
connected cover of the derived subgroup followed by inclusion. In
`IsAmbientLeviCover`, $P$ is the inverse image of $N$ in $C$ and
$f:P\to N$ the restriction. The commutative square and equality of
subgroup functors impose this condition on all test schemes. Both $P$
and $N$ have pinnings over the algebraic closure $K$.

`DiagramLeviCoverStatement` asserts injectivity of $df$ over $F$ and
$K$, with a unique linear action of $N$ on the Lie algebra of $P$ over
each field making $df$ equivariant. Given a cocharacter map $e$ induced
by $f$ on the chosen tori (`IsLeviTorusMap`), a geometric toral Lie
coordinate $x$ on $P$, and a rational central element $Z$ on $N$ with
coordinate $z$, it also asserts

$$
\mathcal C_N(e_K x+z)=df(\mathcal C_P(x))+Z.
$$

Here $\mathcal C$ denotes the rational locus `stableToralClass` of a
geometric adjoint orbit. The formula includes empty loci.

The basis for the comparison is that the ambient cover has finite étale
kernel and every geometric point of $N$ lifts to $P$ up to the connected
centre of $G$. Indeed the central factor of a central-times-derived
decomposition lies in $N$, so the derived factor lies there too.
Central factors have trivial adjoint action. Injectivity then lets one
descend both the action and the preimage of a rational point after
subtracting $Z$. No rational lifting of conjugators is assumed.

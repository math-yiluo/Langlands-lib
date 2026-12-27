# The rational standard Levi selected by a dual cocharacter

In Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.3.3, p. 60, the Galois action stabilizes a standard pair on the
dual side. The paragraph after (1) passes to a Levi over the ground field.
`Langlands.Endoscopy.MW.PinnedLeviStatement` gives this step for a standard
pair defined by a fixed dominant cocharacter of the dual torus.

Let $K$ be an algebraic closure of a characteristic-zero field $F$. Take
pinning data $p$ with rational chamber, so the ordinary Galois action on
the root datum is already based. Suppose $x$ in the character lattice of
the pinned torus is dominant and fixed by the star action. In the dual
group $x$ is a cocharacter. There is a dominant, star-fixed cocharacter
$\nu$ on the original side such that for every absolute root index $i$,

$$
\langle x,\alpha_i^\vee\rangle=0
\quad\Longleftrightarrow\quad \langle\alpha_i,\nu\rangle=0.
$$

The conclusion gives a Levi space for the identity automorphism with origin
$1$. Its group $M$ is quasi-split with a rational splitting $q$ over $K$.
`Weighted.DiagramStandardFace` identifies its torus and root coordinates
with the standard subsystem cut out by $\nu$, including the action on the
character lattice. The inclusion is the Levi inclusion of the displayed
pair. Both its centralizer and its parabolic are defined by the same
$F$-cocharacter lifting $\nu$. A central $x$ is allowed, so this includes
the full group.

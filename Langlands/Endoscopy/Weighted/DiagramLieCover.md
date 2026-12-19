# Simply connected and central components of a toral Lie class

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.3,
p. 151, uses the Lie algebra splitting given by the simply connected
cover of the derived subgroup and the connected centre.
The same decomposition gives the translation of the class in each
inner form in *Endoscopie tordue*, manuscript §3.8, p. 36.
`DiagramLieCoverStatement` isolates this step,
over a field $F$ of characteristic zero with algebraic closure $K$.

For a geometric pinning with a torus defined over $F$, the central
coordinate $y$ belongs to the scalar extension of the common kernel
of the roots on cocharacters. `diagramCentralVector` evaluates it on
the characters of the torus. In `IsDiagramCentralLie`, a rational Lie
element must belong to this geometric toral class and its extension to
$K$ must be fixed by the adjoint action of every geometric group point.
The first assertion says that invariance of the central toral orbit
under the star and coefficient actions is equivalent to the existence
of a unique such rational element. This uses the fact that the Weyl
group fixes the central summand pointwise.

`IsDiagramLieCover` specifies an actual composite $f:A\to G$ through
the simply connected cover of the derived subgroup. It requires that
the map $e$ on cocharacters agree with $f$ on the pinned geometric tori,
that matched roots restrict to one another, that their coroots map to
one another and that $e$ intertwine the two star actions. For semisimple
root datum of $A$, the statement asserts that the differential of $f$
is injective and that the sum `diagramLiePoint` is a bijective system of
toral coordinates. In these coordinates regularity is tested on the
cover. Equality of Weyl orbits amounts to equality of the central
coordinates and equality of the orbits on the cover. Galois invariance
of an orbit is equivalent to invariance on both summands.

Finally, for a rational central element $Z$ as above, the rational
locus of the class with coordinates $(x,y)$ equals
\[
 \{df(V)+Z : V\in \operatorname{stableToralClass}(a,
                      \operatorname{diagramToralPoint}(x))\}.
\]
Here $a$ denotes the pinning data for $A$. This formula uses conjugacy
over $K$ and the differential on dual-number kernels over $F$.
It arises from the surjectivity on geometric points of multiplication
from the cover and the connected centre together with the uniqueness
of the Lie splitting. Both rational loci may be empty.

# The marked square on the pointed base

Ngô, *Le lemme fondamental pour les algèbres de Lie* (Publ. Math. IHÉS
111, 2010), p. 98, proves Proposition 5.5.1 using the torus identification
at the chosen lift of infinity. `PointedModificationSquareStatement`
extracts the neighborhood and parameter needed for an implementation by
étale gluing. It treats the geometric construction separately from the
identification of the centralizer with a torus.

Let $X$ be a smooth separated curve over a field, $x$ a rational point,
$P\to X$ an étale cover with a chosen lift $r$ of $x$, and $T\to C$ a map
étale over the indicated regular open of $C$. Here no surjectivity of $P$
is needed. For a parameter family $a$ over $A$ take the pointed base $S$
with its tautological lift at $x$. Write $c$ for the pulled back parameter
and $z$ for the section of $S\times X$ at $x$.

The statement gives a `ModificationSquare` with open piece the complement
of $z$. Its étale piece maps both to $T$, lifting $c$ over the regular open,
and to $P$ over $X$. On the marked lift these maps agree with the tautological
toral point and the pullback of $r$, respectively. The entire pullback of
$z$ to the étale piece is this one lift. `MarkedModification` also supplies
a function $t$ on the étale piece cutting out the lift as a scheme, and a
unit $u$ on the overlap whose underlying section is the restriction of $t$.
This allows a cocharacter to be evaluated on the overlap. The equation is
formulated on maps from arbitrary test schemes to keep track of multiplicity.

The construction is motivated by a local parameter on $X$ at $x$. After
restricting to its domain and the regular locus, one can use the toral and
outer covers together and shrink the étale neighborhood to the chosen lift
as in `EtaleMarkedNeighborhoodStatement`.

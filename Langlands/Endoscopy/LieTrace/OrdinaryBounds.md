# Integral torus charts and the bounded supports of ordinary rows

This module states five facts about semisimple elements of rational Lie algebras and about
the diagrams of ordinary Lie algebra endoscopy. It also states that together they imply
`OrdinaryBoundsStatement`, the hypothesis on finite fibres and bounded supports of the
ordinary rows in `ComparisonReductionStatement` (module
`Langlands.Endoscopy.LieTrace.ComparisonReduction`). Unless said otherwise, $F$ is a
non-archimedean local field of characteristic zero, `𝒪[F]` is its valuation ring and $K$
is an algebraic closure of $F$.

## Torus charts and integrality

A `TorusChart x` of a rational element $x$ of the Lie algebra of $G$ consists of a maximal
torus $T$ of $G$ defined over $F$ and a coordinate $t \in \mathfrak t(F)$ mapping to $x$.
Nothing is asked of the centralizer of $x$, so elements that are semisimple but not
regular have torus charts too. A `RegularChart x` (module
`Langlands.Endoscopy.LieTrace.OrdinaryGeometry`) additionally asks that $T$ represent the
centralizer of $x$ and that $x$ be regular; `RegularChart.toTorus` forgets these two
fields.

For a character $\alpha$ of $T_K$, `TorusChart.value K X α` is the differential of
$\alpha$ evaluated at $t$, an element of $K$. For $c \in F$, `TorusChart.Integral K X c`
says that $c\,d\alpha(t)$ is integral over `𝒪[F]` for every character $\alpha$ of $T_K$:
the scaled element $cx$ has integral eigenvalues on the torus.

## The cutoff sets

`ChartCutoffStatement` asserts that for each connected reductive group $G$ over $F$ there
are subsets $U_c$ of the rational Lie algebra, one for each $c \in F$, such that

- every $U_c$ is open and closed;
- every $U_c$ is stable under the adjoint action of the rational points;
- every $U_c$ is a union of stable classes: if $y$ is conjugate to $x$ over $K$, then
  $x \in U_c$ exactly when $y \in U_c$;
- an element $x$ with a torus chart $X$ lies in $U_c$ exactly when `X.Integral K c` holds;
- every element lies in $U_c$ for some nonzero $c \in$ `𝒪[F]`.

Mathematically one may take a faithful finite-dimensional representation $\rho$ of $G$
and let $U_c$ be the set of $x$ for which the characteristic polynomial of $d\rho(cx)$
has coefficients in `𝒪[F]`. The coefficients are polynomial functions of $x$ and
`𝒪[F]` is open and closed in $F$, so $U_c$ is open and closed. The characteristic
polynomial is invariant under conjugation over $K$. For $x$ with a torus chart, the
eigenvalues of $d\rho(x)$ are the values $d\lambda(t)$ at the weights $\lambda$ of $\rho$
restricted to $T_K$. A monic polynomial over $F$ has coefficients in the integrally closed ring `𝒪[F]`
exactly when its roots in $K$ are integral. The weights of a faithful representation
generate the character group of $T_K$ and the integral elements of $K$ form a ring, so
membership is equivalent to `X.Integral K c`. The $k$-th coefficient of the characteristic
polynomial of $d\rho(cx)$ is $c^k$ times that of $d\rho(x)$, so a nonzero $c$ of large
valuation puts $x$ in $U_c$.

## Compactness

`ChartCompactnessStatement` asserts that for a connected reductive $G$ and $c \neq 0$, the
rational elements stably conjugate to some $x$ having a torus chart $X$ with
`X.Integral K c` form a family bounded up to rational conjugacy (`BoundedOrbits`).
Mathematically: a stable conjugate $y$ of $x$ is semisimple with the same eigenvalues in
every representation, so it lies in the Lie algebra of a maximal torus defined over $F$
(see the next section) and its coordinates there are again $c$-integral. There are
finitely many rational conjugacy classes of maximal tori defined over $F$. On the Lie
algebra $\mathfrak t'(F)$ of one such torus $T'$, the characters of $T'$ over a finite
splitting field $E$ give a linear embedding $\mathfrak t'(F) \to E^r$ with closed image,
and the elements whose coordinates lie in $c^{-1}\mathcal O_E$ form a compact set.

## Torus charts of geometrically toral elements

`TorusChartsStatement` asserts, for a connected reductive group $G$ over an arbitrary
field $F$ of characteristic zero with algebraic closure $K$ (not only for local fields),
that a rational element $x$ of the Lie algebra which is conjugate under $G(K)$ into the Lie
algebra of some maximal torus of $G_K$ has a torus chart. Mathematically: such an $x$ is
semisimple. In characteristic zero its centralizer $Z_G(x)$ is smooth, and its identity
component is reductive and contains a maximal torus of $G$, namely a conjugate of the
given torus of $G_K$. A maximal torus $T$ of $Z_G(x)^\circ$ defined over $F$ exists by
Grothendieck's theorem; it is a maximal torus of $G$. As $x$ is a semisimple element of the
centre of the Lie algebra of $Z_G(x)^\circ$, it lies in the Lie algebra of the central
torus of $Z_G(x)^\circ$, hence in $\mathfrak t(F)$.

## Finite stable classes of semisimple elements

`SemisimpleRepsStatement` asserts that for a connected reductive $G$ the stable class of an
element having a torus chart has a finite transversal of rational orbits (`Orbits`). It
extends the regular case `StableRepsStatement` (module
`Langlands.Endoscopy.LieKernel.Representatives`). Mathematically: the rational orbits in
the stable class of a semisimple $x$ correspond to the kernel of the map from the Galois
cohomology $H^1(F, Z_G(x))$ to $H^1(F, G)$, and the Galois cohomology of a linear algebraic
group over a non-archimedean local field of characteristic zero is finite (Borel and
Serre).

## Finiteness of the diagram fibres

`DiagramFibresStatement` asserts, for an `OrdinaryContext K G S H` with $G$, $S$ and $H$
connected reductive, that the set of rational elements $x$ of the Lie algebra of $G$
admitting a diagram `C.Diagram y x` from a row $y$ has a finite transversal of rational
orbits (`Orbits`), and that the same holds for the set of rational elements $w$ of the
Lie algebra of $H$ admitting a diagram `C.Diagram w z` to a regular element $z$ of the
Lie algebra of $G$.

Mathematically: a diagram from $y$ to $x$ carries a regular chart of $y$, an admissible
embedding of its torus into $S$ sending the coordinate of $y$ to that of an element $z$ of
the Lie algebra of $S$, and a regular chart of $x$ whose torus is identified with that of
$z$ by the inner twist followed by conjugation, again matching coordinates. Over $K$, an
admissible embedding is the isomorphism of pinned tori induced by the given isomorphism of
cocharacter lattices, composed on each side with a conjugation onto the pinned torus; such
conjugations are unique up to the Weyl groups $W_H$ and $W_S$. Hence, for a fixed $y$ with
pinned coordinate $v$, every possible $z$ is conjugate over $K$ to the image of one of the
finitely many Weyl translates $wv$, $w \in W_H$, and every possible $x$ lies in one of
finitely many stable classes of $G$. For a fixed regular $z$ of the Lie algebra of $G$ with
pinned coordinate $u$ on the side of $S$, every possible $w$ has a pinned coordinate whose
image is one of the finitely many translates $w'u$, $w' \in W_S$, so $w$ lies in one of
finitely many stable classes of $H$. No compatibility of the two Weyl groups is used: the
correspondence need not descend to the Weyl quotients, and a fibre may meet several stable
classes.

All elements in these fibres are regular, because a diagram carries regular charts of both
ends. Over a non-archimedean local field of characteristic zero a stable class of regular
semisimple elements is a finite union of rational orbits, because the rational classes in
it inject into the finite Galois cohomology group of the centralizer torus. Both fibres are
stable under rational conjugation: conjugating by $g$ moves the chart, and the lift in the
simply connected cover is changed by a lift of the image of $g$ modulo the centre, which
exists over $K$. So each fibre is a union of some of finitely many rational orbits.

## The reduction

`OrdinaryBoundsReductionStatement` asserts that `ChartCutoffStatement`,
`ChartCompactnessStatement`, `TorusChartsStatement`, `SemisimpleRepsStatement` and
`DiagramFibresStatement` imply `OrdinaryBoundsStatement`.

The rows need not be regular in $H$. An element $y$ of `C.Rows` is conjugate over $K$ to
an element $v$ of the Lie algebra of the pinned torus of $H$, at which no root of $S$
vanishes after the pinned tori of $H$ and $S$ are identified compatibly with the given
isomorphism of cocharacter lattices. An `OrdinaryContext` matches coroots and the images
of the dual tori, but it does not require this identification to carry each root of $H$
to a root of $S$ on all cocharacters; that requirement is the separate condition
`OrdinaryContext.CarriesRoots` (module `Langlands.Endoscopy.LieKernel.OrdinaryRoots`).
Without it a root of $H$ may vanish at $v$; for instance a central element of the Lie
algebra of $H$ can be a row. The reduction therefore only uses that every row is conjugate
over $K$ into the Lie algebra of a maximal torus, and it works with torus charts.

Finite fibres. The fibres of the image relation are the diagram fibres of
`DiagramFibresStatement`. Every row has a torus chart by `TorusChartsStatement`, applied to
the pinned torus of $H$ over $K$, so its stable class has a finite transversal by
`SemisimpleRepsStatement`. An element $w$ with a diagram to some $z$ has the regular
chart of the diagram, hence a torus chart, and the same statement applies.

Cutoffs. Given a compact set of the Lie algebra of $G$, finitely many of the open sets
$U_c$ of $G$ cover it, and the product of their scalings is a single nonzero $c$ for which
every torus chart of every element having a rational conjugate in the compact set is
$c$-integral, because $U_c$ is invariant under rational conjugation and recognizes
integrality on all torus charts. The two ends of a diagram have $c$-integral regular charts
for the same $c$, because the diagram identifies their tori with that of the middle
element over $F$, carrying coordinate to coordinate. The rows selected are those whose
element lies in the set $U_c$ of $H$, and the cutoff set on $H$ is $U_c$ itself.

- A row having a source point with a rational conjugate in the compact set is selected:
  the regular chart of the source point in a diagram from the row is $c$-integral, so is
  the regular chart of the row element in the same diagram, and $U_c$ recognizes it.
- The source points of selected rows are bounded: each lies at the end of a diagram whose
  other end is in $U_c$, so its regular chart is $c$-integral, and
  `ChartCompactnessStatement` for $G$ applies.
- The points of the stable classes of the elements of selected rows are bounded: such an
  element has a torus chart, which is $c$-integral since the element lies in $U_c$, and
  `ChartCompactnessStatement` for $H$ applies to its stable class. This includes rows that
  are not regular and have no diagram.
- A rational conjugate of a point of the stable class of the element of a row lies in
  $U_c$ exactly when that element does, since $U_c$ is invariant under rational
  conjugation and a union of stable classes.

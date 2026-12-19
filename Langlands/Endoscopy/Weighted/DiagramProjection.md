# The character square from a twisted torus diagram

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.3
(p. 151) separates the central and semisimple parts of the toral map.
In §6.3 (pp. 170–173) the inverse cocharacter map on the two simply
connected covers enters the nonstandard comparison. This module gives
a character criterion for using that comparison after projecting off
the two centers.

Let \(L,H\) denote the two ambient groups in the diagram and \(G\)
the group contributing the extra barred center. Write \(A,B\) for
the covers. The map used before inversion takes cocharacters \(a\)
of the torus of \(H\) and \(b\) of the connected center of \(G\) to
\[
             \pi(f(h(a))+g(b)).
\]
The equation `IsDiagramTranspose` evaluates the corresponding
character pullback \(\varphi\).

`DiagramAmbient.map_center` proves that central \(a,b\) have central
image in \(L\). For a root of \(L\), use the corresponding row of
the root table. At \(y=e(h(a))+b\) the barred root vanishes by
linearity, the formula for the root of \(H\), and the two central
conditions. The cocharacter \(g(y)\) is fixed by the twist. Each
summand in the orbit sum, multiplied by the second root factor, is
therefore the value of this same barred root at \(y\). Its vanishing
proves the claim, including rows with a nontrivial factor.
`DiagramAmbient.transpose_centers` evaluates the character equation
with one central variable zero and then the other. It gives the
`centers` condition in `ProjectionSquare`.

`CoverCharacters` expresses restriction of a character by evaluation
against the cocharacter map of the cover. `DiagramProjectionStatement`
asserts the existence of both identifications of cover characters with
the integral duals of the corresponding coroot lattices. With these
identifications every transpose of the diagram satisfies the full
`ProjectionSquare`, including the rational character restriction for
the specified `IsDiagramIsogeny`. The statement takes the ambient
diagram and the paired isogeny as inputs. It does not construct them
from endoscopic data.

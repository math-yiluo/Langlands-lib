# The nonstandard triple on the derived covers

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.9.3, p. 925, pass from a nonstandard comparison of Levi
groups to one on the simply connected covers of their derived groups.
VII.9.5, p. 929, uses this construction in the global induction.

`NonstandardCoverTripleStatement` gives the construction over a field
for a `LeviTriple` $L$ on $M,N$ and `DiagramDerivedCover` maps $X,Y$
from $A,B$ to $M,N$. Each cover must identify the chosen simple roots
in both directions (`CoverIsogeny.Based`). There is a unique `Triple`
$T$ on $A,B$ satisfying `CoverIsogeny.Induced`. In rational cocharacter
spaces and on the signed roots of $B$ the equations are

$$
 Y_*T.j_* = L.j_*X_*,\qquad
 X_{\rm ind}(T.\tau i)=L.\tau(Y_{\rm ind} i),\qquad
 T.b(i)=L.b(Y_{\rm ind} i).
$$

Here the index maps run from the cover to the group below, while
$\tau$ runs from the second root system to the first. In particular
the comparison retains the given positive factors without a common
rescaling. The conclusion includes the rational chambers, positivity
and Galois compatibility required of the triple. It does not assert
the strict inequality of induction parameters used on p. 929.

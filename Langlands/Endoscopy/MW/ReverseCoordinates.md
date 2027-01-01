# The reverse construction in specified dual Levi coordinates

`ReverseCoordinatesStatement` gives a matrix criterion for the step of
Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue I*,
I.3.4, pp. 62–63, that places a reverse pair in an embedded twisted Levi.
Use the actual cocycle of the ambient datum as reference. For an embedded
endoscopic Levi $C$ and a joint Levi $M$, `Placement` asks that conjugation
by $(x,1)$ for $x$ in the ambient dual group identify both reverse
commutants with the L-group and twisted L-space of $M$.

This holds exactly when one can conjugate the ambient datum by $x$ and
find an elliptic datum of $M$ on the conjugated smaller extension, with
the same cocycle, whose product at $1$ is the conjugated ambient datum.
In particular the two new parameters coincide with $x\widetilde s x^{-1}$.
These are the conditions in `Coordinates`. The criterion combines exact
restriction with equivariance of the reverse commutants.

For two such choices $x,y$, even in different joint Levis, the element
$yx^{-1}$ realizes the equivalence of pairs of I.3.2. This compares the
choices for a fixed embedded index as used in I.4.11. The criterion is
on the dual side. Whether a rational Levi space realizes the target and
whether the smaller datum is relevant are separate questions.

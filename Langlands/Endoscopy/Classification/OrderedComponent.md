# Orbital quotient measures on the outer component

`Langlands.Endoscopy.Classification.LocalGroup.OrderedComponentStatement`
provides the quotient identifications used in [ordered descent](OrderedDescent.md)
for a connected acting group or for orbits on the other component of a
group of index two. The application is the convention for the full even
orthogonal group and its parabolics in Atobe, Gan, Ichino, Kaletha, Mínguez
and Shin, arXiv:2410.13504v3, §1.2, p. 17. The statement is an internal
application of [quotient measure transport](../../Analysis/Local/OpenHomQuotientHaar.md).

Write $L^\circ$ for the open identity subgroup of the packet group $L$.
The first assertion concerns an open subgroup $H$ containing $L^\circ$,
with the Haar measure restricted from $L$. The second concerns a cut
on an open subgroup $H$ and uses its Levi $M$ with the specified Haar
measure. In this case the conjugating subgroup for the packet row is
$M^\circ=M\cap L^\circ$ with the restricted Levi measure.

In each case fix a packet row and one ordinary orbit per term, on $H$ or
$M$ respectively. `CalibratedRow` identifies the points and requires
that the restriction of the ordinary centralizer measure to the packet
stabilizer be a right-invariant Haar measure satisfying the Weil formula
with the given packet quotient measure, in the sense of `IsCompatible`.
The component hypothesis is the disjunction of two cases.

* $H=L^\circ$.
* $[L:L^\circ]=2$ and every chosen point is outside $L^\circ$ when
  included into $L$.

The conclusions give `Ambient` and `OnLevi` presentations, respectively,
with exactly the prescribed ordinary orbits. Thus each corresponding pair of
quotients admits a measure-preserving measurable equivalence identifying the
orbit maps. There is no assertion about a full orbit of an inner point when
$H$ is disconnected.

To see why the index alone suffices in the second case, write $G$ for
$H$ or $M$ and $y$ for the chosen point. The centralizer $Z_G(y)$ contains
$y$. Every $g\in G$ outside $L^\circ$ satisfies $y^{-1}g\in G\cap L^\circ$.
Consequently the open inclusion of $G\cap L^\circ$ meets every left coset
of $Z_G(y)$. This is the covering hypothesis for the transport of compatible
quotient measures. The index is imposed only on $L^\circ$ in $L$.

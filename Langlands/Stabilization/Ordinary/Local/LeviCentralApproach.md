# Central approximation on the local orbital index

`Langlands.Stabilization.Ordinary.Local.LeviCentralApproachStatement`
works at any place $v$ of a number field $F$. Take local test data $H$.
For each component $M_i$ give a morphism $j_i:M_i\to G_i$ representing
the dynamic centralizer of some cocharacter of the ambient component $G_i$.
Let $p$ be a function on the strongly regular orbital index of $H$, continuous
on the strongly regular points of each component in the local point topology.
The target of $p$ can be any topological space.

Then `CentralApproach` holds for the set of indices $(i,x)$ at which
$j_i(x)$ is strongly regular in $G_i$. More explicitly, given a strongly
regular point $x$ of $M_i$, a neighborhood of $1$ in $M_i(F_v)$ and a
neighborhood of $p(i,x)$, there is a point $z$ in the first neighborhood
such that

* $z$ commutes with all rational points and its base change commutes with
  all geometric points,
* $zx$ and $j_i(zx)$ are strongly regular in their respective groups,
* $p(i,zx)$ lies in the second neighborhood.

## Origin and use

This is the topological step connecting `LeviRegularShiftStatement` with
`CentralOrbitalDetectionStatement` for the regular testing in Arthur,
*A stable trace formula III*, §3, pp. 31–38. The exceptional parameters for
a fixed point form a finite set. Every neighborhood of the identity in
$F_v^\times$ is infinite, including at archimedean places. Continuity thus
permits both neighborhood constraints to be imposed before excluding the
bad parameters. This statement supplies the approximation hypothesis only.
Continuity of the translated orbital integrals is a separate analytic input.

# Descent parameters in cocharacter coordinates

The parameter group in Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 2, VII.6.4–5, has a presentation by lifted
cochains and a description as two-term Weil hypercohomology. This
module relates the former, from `DescentEdges`, to the latter in
the coordinates used by `TwistedElliptic.MarkedChains`.

For a map \(g:B\to C\) of commutative group schemes and a Weil
projection \(p\), `DescentChart.DualCoordinates` specifies isomorphisms
from the two terms of a chart to the complex characters of the
geometric cocharacter groups of \(C\) and \(B\), respectively. They
must intertwine the Weil actions, identify the differential with
pullback along \(g\), and detect continuity of first cochains by
evaluation on all cocharacters.

Under these hypotheses `DualCoordinates.cohomology` is a group
isomorphism from the chart parameters to `TorusDual.H1 p g`. To
prove it, project both lifted entries and apply their coordinate
maps. Every pair lifts pointwise by the surjectivity assumptions on
the chart. The coordinate compatibilities identify both cycle laws
and the regularity condition in both directions. A total boundary
in the target lifts precisely to a pair whose projection is a
change of representative. This identifies the kernel and proves
bijectivity on the quotients.

`DualCoordinates.evaluate` then gives a faithful pairing with total
Weil chain cycles. Its formula on a lifted cycle is evaluation of
the projected first cochain on the bars and the projected second
entry on the vertex. Identifying these chain evaluations with
continuous characters of a relative adelic group requires a
further transfer argument.

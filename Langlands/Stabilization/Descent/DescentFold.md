# Pairing restrictions on the numbered component

`DescentFoldStatement` concerns a realized geometric row, a valid cycle
of a component $i$ of the second diagram, the `Cycle.ReturnBounds`
for that cycle, and a simultaneous numbering
with parameter $a>0$ and kind $k$ as in `DescentNumbering`. It keeps the
actual host and relative index $d$ of the cycle. `FoldLimits` asserts
that $d>0$ and puts the following bounds on the $d$ copies of the rank
$n$ component. Here $n$ counts the vertices of the component. The last
column lists the level of $b$ on which every pair of **first** simple
roots has even Cartan entry, as expressed by `evenAt`.

| Host | `rankRoom` | Even pairings required |
| --- | --- | --- |
| $A_{2m}$ | $dn\le m$ | $2a$ |
| $A_{2m-1}$ | $dn\le m$ | $a$ |
| $D_m$ with involution | $m\ge4$ and $dn<m$ | $2a$ |
| $E_6$ | $dn\le4$ | none |
| $D_4$ with triality | $dn\le2$ | none |

In addition $k$ is `G2` if and only if the host has triality.

This formulation extracts restrictions behind Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, III.6.1,
pp. 377–379. The rank bound comes from the dimension available to the
orthogonal translates after taking the first return on one factor.
The scale ratio is three for triality and two for an involution. For the
odd path, two fixed roots pair evenly. At a fork, pairing against an
exchanged pair gives an even sum. For the even path, fixed roots have a
half in the restricted system. The larger level in the nonconstant
component forces a short partner. A short first root gives an even
column, and a long first root gives an even row. Equal-scale entries
are symmetric by the numbering and the triple relation. These
facts account for the parity restrictions. In particular the conclusion
retains geometric information even in cases where the numerical rank
bound alone would allow a wrong orientation.

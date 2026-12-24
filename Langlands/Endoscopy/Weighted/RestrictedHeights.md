# A place viewed in the global height space

Halleck-Dubé, Definition 16.9 and Remark 16.10 (p. 153), uses the global space even
for a single place. `ChamberRestriction.block` implements the corresponding
change to the chamber data of a `HeightBlock`. It keeps the classes, measures
and densities, selects local chambers, applies the adjoint projection, and
multiplies heights by a real scalar $d$ representing the residue degree.
The maps and the compatibility of the chambers are given as a
`ChamberRestriction`.

`endpoints` proves that when a supporting family has precisely the values
$p$ and $p+t x$, both projected values still occur after chamber selection.
For an endpoint $p$ with other endpoint $q$, maximize in the direction
$u=\pi p-\pi q$, with $\pi$ the adjoint projection. A selected chamber
exists above this direction. If it has value $q$, the maximizing inequality
against a chamber of value $p$ gives $\langle u,u\rangle\le 0$. Thus it
still realizes $\pi p$. Interchanging the endpoints proves the other
inclusion needed for equality of ranges. The argument allows coincident
endpoints or a projection that collapses the segment.

`segment` applies this result to the negative heights on the support of an
admissible block with local segment parameter $t$. The new direction is
$\pi x$ and the parameter is $dt$ for $d\ge 0$. `constant` handles constant
families. `block_mass` and `block_moment` give unchanged mass and first
moment multiplied by $d$. The latter follows by pulling a constant through
the class integrals and finite sum. These formulas do not require that the
new family of face integrals descends to Levi values.

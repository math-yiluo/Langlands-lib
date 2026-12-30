# Localizing a stable test at a projected class

For a regular auxiliary lift $p$, `StableSpace.projectedClass p` is the
image under the auxiliary projection $\pi$ of the rational points
geometrically conjugate to $p$ upstairs. This set controls which test
values enter the stable orbital sum. The construction is derived for the
auxiliary test spaces in the local transfer setting of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, I.2.4 (pp. 34–35) and
I.4.11(i) (pp. 95–96).

`isClosed_projectedClass` proves closedness in characteristic zero. The
finite set of rational representatives expresses the projected class as
a finite union of images of downstairs orbits. For the reverse inclusion
one lifts the conjugating element by surjectivity on rational points.
Each image is closed by `semisimpleOrbitProper`.

`restrictTest` multiplies an auxiliary test by the indicator of the
inverse image of a downstairs set. Membership must be locally constant
upstairs wherever the original test is nonzero. At the other points the
test already vanishes on a neighborhood. Projection kills the auxiliary
center, so this operation preserves the transformation law. The old
compact bound for the projected support still applies.

`orbital_congr` checks equality on the projected class by evaluating the
integrands on representatives of the quotient. `orbital_restrictTest`
then computes the effect of an indicator constant on this class. Finally,
`localize` restricts the projected support to any open neighborhood of the
class in characteristic zero, preserving the stable evaluation at $p$.
The intersection of the class with a compact support bound is compact.
Zero dimensionality provides a clopen set containing that intersection
inside the prescribed neighborhood. Its indicator preserves all required
values, including the zeros outside the compact bound.

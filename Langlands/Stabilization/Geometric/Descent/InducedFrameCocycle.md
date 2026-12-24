# Induced central kernels and frame classes

Arthur, *A stable trace formula II. Global descent formulas*, §1, pp. 11–13,
uses a quotient by the induced central torus. For the K-condition one needs
control of the image of simply connected cohomology in each component.
`ComponentQuotient.sameImage_iff` proves that two continuous cocycles in
the common simply connected cover have the same image in the original
component exactly when they have the same image in its quotient. This is a
cohomological consequence of the induced kernel hypothesis.

`FramePoints.Crossed` expresses the locally constant crossed homomorphism
condition on the points of any group scheme over the algebraic closure.
It is preserved under projection and under twisting by a geometric point
of a connected reductive group. Local constancy of the orbit of this point
ensures local constancy of the twist.

For an induced torus, `induced_coboundary` first finds a finite Galois
extension on whose fixing subgroup the cocycle is trivial, using openness
of the fibre at the identity. Finite Galois recovery supplies values over
that extension. The induced torus form of Hilbert 90 for faithfully flat
cocycles produces a trivialization there. Extending it back gives the
required geometric point.

When two cocycles agree after projection, their pointwise ratio lifts
uniquely to the torus. Applying a left inverse of its embedding proves
local constancy. Centrality lets the lifted ratio satisfy the ordinary
torus cocycle identity. `FramePoints.Crossed.discrepancy` then applies
`induced_coboundary`. For equality of classes downstairs, lift the
witness to the original component and twist the first projected cocycle
by that lift. The discrepancy supplies the remaining correction, and the
product of the two witnesses gives equality upstairs. Conversely the
projection sends an upstairs witness to a downstairs one.

# Smoothness of convolution on a real cover

For continuous compactly supported $f,g$, `SmoothCoverIntegralAt` records
that the integral of $f(y)g(y^{-1}z)$ over a given set of $y$ has a smooth
formula in the projected matrix entries of $z$ near a given point.

Suppose $g$ admits such local matrix formulas. Near any pair $(y,x)$,
continuity of $(a,z)\mapsto a^{-1}z$ gives a product neighborhood on which
one formula for $g$ suffices. For a measurable subset of the first
neighborhood, restrict the measure to this subset and integrate over the
compact support of $f$. Left multiplication by the matrix projecting
$a^{-1}$ is linear in the matrix parameter. The compact linear parameter
integral theorem gives smoothness of this formula near $x$.

The proof glues these formulas by compact induction. It keeps track of an
open neighborhood on which every measurable subset works. For a union
of two such neighborhoods, split each measurable subset into its part
in the first neighborhood and its remainder in the second. Integrability
follows from continuity and compact support, so the integral is the sum
of the two formulas. This proves `SmoothOnRealCover.convolution` by taking
the full support of $f$. Induction gives all positive convolution powers,
including the scaled spin powers for a Haar measure.

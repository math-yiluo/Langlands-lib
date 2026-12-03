# The positive-multiplier Harris real group

`harrisPositiveSimilitudeGroup` is the pullback of the positive real units
under the multiplier of the original real group.
`harrisPositiveSimilitudeEquiv` identifies it with the topological group
product of the positive scalar units and the actual norm-one group.
The map on \((r,u)\) is multiplication of \((rI,r^2)\) with the image of
\(u\) under the unitary inclusion.

The inverse has first coordinate \(r=\sqrt{\nu(g)}\). Multiplying \(g\)
by the inverse scalar similitude of \(r\) makes its multiplier one, and
`AlgebraInvolution.unitaryEquivKernel` gives the second coordinate.
Lean proves the two inverse identities using positivity of the root
and centrality of the scalars. Continuity follows from the matrix and
scalar coordinates and continuity of the square root.

This is the product decomposition behind the positive-multiplier
action on the real domain in Harris–Taylor, *The Geometry and
Cohomology of Some Simple Shimura Varieties*, §III.1, printed p. 92.
The construction uses the positive subgroup and is independent of
whether there are real similitudes of negative multiplier.

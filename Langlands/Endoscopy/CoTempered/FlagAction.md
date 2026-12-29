# The two coefficient actions in chamber coordinates

The comparison of standard intertwining integrals in AGIKMS, Theorem
6.5.1, takes values in two different inducing representations. To change
coordinates under a weak integral one needs equivariance on the
inducing vectors themselves.

`ChamberCoordinates.action` recovers that equivariance from pointwise
agreement on sections. First, the Levi and radical determine the
parabolic, since the projection writes each of its elements as a Levi
element times a radical element. After identifying the parabolics,
lift a vector to a section taking that value at the identity. This uses
continuity of the Levi projection. Apply normalized covariance at a
Levi element to that section and its image. The projection fixes this
element, and both equations involve the same invertible half modulus.
Linearity and cancellation give the desired action on every vector.

`outer_action` and `left_action` apply this argument to the source
coordinates on the maximal and refined modules. The pointwise formulas
follow by right translation from the evaluations at the identity.

`Mixed.IntegralDiagram.Convergence.ofVolumes` combines these actions
with `StandardIntegral.ofOrbit` for both quotient measures. Its inputs
include the identifications of the lifts and subgroups, orbit masses
and their pullbacks to the common radical, the target coefficient
identification, the maximal value formula and the refined multiplier
at a point of convergence. The result supplies the two integral tests
used in the comparison. It does not calculate the self-dual volumes
or assert regularity outside that region.

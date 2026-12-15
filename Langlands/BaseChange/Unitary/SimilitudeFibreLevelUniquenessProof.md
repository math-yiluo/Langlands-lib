# Proof of integral uniqueness in the two stable fibres

`similitudeFibreLevelUniqueness` applies `similitudeRationalOrbitRigidity`
with the exceptional place fixed at the stabilizing place. For a finite
place outside the exceptional set in rigidity and distinct from the fixed
place, replace one component of the reference adele by the proposed level
point. Multiplication by a single-place adele realizes the replacement.
All infinite components and the stabilizing component stay fixed.

The resulting adele belongs to the same stable fibre. It automatically
has norm one. In the ordinary case every rational character has equal
values on locally stably conjugate points, as one sees over the algebraic
closure. Equality at all places implies equality of the corresponding
ideles, and the reference point is rational. In the twisted case
`similitudePositiveCentreNorm` transfers norm-one membership from the
rational parameter.

Apply `similitudeFibreRationalApproximation` to the modified point. For
the ordinary fibre a conjugating adele projects to local conjugators at
all places, so a singleton suffices as the compact set at the stabilizing
place. For the twisted fibre the rational lift agrees away from that place.
There it still has the prescribed stable norm, so its orbit meets the
finite set of representatives supplied by local matching. In either case
rigidity identifies the rational lift with the reference class at the
varying place. Transitivity then gives the desired conjugacy.

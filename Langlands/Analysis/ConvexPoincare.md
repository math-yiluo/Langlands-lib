# The Poincaré homotopy on an open convex set

For a smooth closed form of positive degree on a convex open set containing
zero, pull the form back under \((x,t)\mapsto tx\). This pullback is smooth
and closed on the open preimage of the original set, which contains every
segment with \(0\leq t\leq 1\). Contract the pullback with the vertical
vector \((0,1)\) and restrict the remaining directions to \((v,0)\).
The primitive is the integral of this contraction over the time interval.

The proof uses the exterior derivative on continuous alternating maps.
Evaluating closedness of the pullback on the vertical vector followed
by horizontal vectors gives the exterior derivative of the contraction
as the time derivative of the horizontal restriction. The parameter
integration formula moves the exterior derivative through the integral.
The fundamental theorem of calculus then evaluates the horizontal
restrictions at the endpoints. The radial map is the identity on the
horizontal space at time one and has zero horizontal derivative at time
zero. Since the form has positive degree, only the time-one term remains.

The Poincaré lemma supplies the local exactness used by Borel–Wallach,
*Continuous Cohomology, Discrete Subgroups, and Representations of Reductive
Groups*, second edition, VII.2.2, printed p. 140. This module gives the
radial proof on a convex open set. The source ID is
`borel-wallach-2000-continuous-cohomology-2nd-ed` and the retained PDF SHA-256
is `05a054dba5e4c3a8e2098248b2a91cc3b0863af009ffa93806e748ad7a95e142`.

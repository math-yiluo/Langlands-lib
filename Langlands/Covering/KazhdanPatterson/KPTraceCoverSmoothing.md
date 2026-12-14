# Smooth cuspidal images on the covering quotient

`exists_kpTraceCoverSmoothing` specializes the Hilbert–Schmidt criterion
`exists_cuspidalImage_hilbertSchmidt` to the automorphic quotient of the
Kazhdan–Patterson cover. It assumes positive rank, coefficients killed by the
covering degree, a rational splitting, a finite nonzero invariant quotient
measure and the indicated local topology hypotheses. For the resulting
parabolic family and radical lifts the criterion still requires smooth
cuspidal representatives with a growth exponent common to all derivatives
of each individual representative.

The normalization `kpTraceNormalize` divides a point on the left by the
lifted section evaluated at its projected determinant norm. The section
from `exists_kpSplitCentreLift_eq_range` takes values in the lifted split
centre, so this preserves the coset and gives a representative of determinant
norm one. The range of the rational lift is the other factor in the subgroup
defining the quotient, giving rational invariance.

For full support, second countability yields a support point of the nonzero
measure. A right translation sends it to any given point of a nonempty open
set. The preimage of that set is a neighborhood of the support point and
has positive measure. Invariance gives the same conclusion for the set itself.

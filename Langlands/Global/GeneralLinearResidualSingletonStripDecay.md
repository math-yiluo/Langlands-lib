# A decay criterion for the whole-plane singleton contour shift

The residue formula in Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*,
§III.6, p. 660, first clears the factors of the singleton crossings. A
uniform inverse-power bound on the resulting numerator is sufficient for
the convergence hypotheses of the untruncated shift.

`HasIntervalCentreStripDecay` uses the full imaginary Euclidean norm,
including the transverse coordinate, and requires an exponent larger than
the dimension of that space. `integral_singletonPlaneShift_of_decay`
assumes a measurable cleared numerator, slice holomorphy and this bound.
It preserves the intrinsic volume and the reciprocal-normal density in
`integral_singletonPlaneShift`.

The endpoint walls stay a positive real distance from each pole. On a
crossing plane the surviving factors are bounded below by the real
distances to the other poles, whose abscissae are distinct. The inverse line
coordinates of a plane point have the imaginary height of that pole,
so the decay bound there uses exactly the intrinsic Euclidean norm of the
plane. The inverse power is integrable on the ambient space and on each
plane. On a fixed slice the imaginary heights of the finitely many poles
are bounded. At sufficiently large positive and negative heights every
pole factor is therefore bounded below by its positive slope. The norm
of the imaginary variable is at least the absolute height, giving
a uniform bound tending to zero along each horizontal segment.

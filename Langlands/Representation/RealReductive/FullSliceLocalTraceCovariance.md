# Covariance of local trace densities

`fullSlicePullbackTest` precomposes a full slice test with a smooth
homeomorphism. The full-slice characterization of tests ensures smoothness
and compact support of the pullback.

A continuous local trace density on a full slice is conjugation invariant
on the regular set. Translation by a central element acting by a scalar
multiplies the density there by the same scalar.

For either transformation, test on the intersection of the original
trace neighborhood with the pullback of the translated trace neighborhood.
Transport the test by the inverse transformation and change variables
using the measure pushed forward from the slice. The resulting integrated
operator is a scalar times the original integrated operator conjugated
by the representation action, with the identity conjugation in the
central translation case. Cyclicity computes the trace of the transformed
operator. Local test separation then gives the pointwise identity.

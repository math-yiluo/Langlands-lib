# The regular test formula on a weighted exponential slice

`IsRegularSliceTestDensityNear` means that a distribution on an open part
of the fixed Lie algebra acts by the integral of a specified function on
all real tests whose support lies in the regular locus and sufficiently
near zero. It imposes no integrability assumption across the singular set.

The formula here is derived from the regular Haar representation on the
group, using the same product coordinates as the radial Casimir equation.
The measure on the fixed space may be any additive Haar measure.

First the zero extension of the smooth regular representative is measurable.
Conjugating a test supported where both the argument and its conjugate are
regular gives equal integrals against the two representatives. Haar measure
and the distribution are conjugation invariant. Uniqueness for continuous
functions on this open set then gives pointwise equality there. This uses a
general boundaryless manifold model.

In exponential coordinates take a test whose support projects to points
with regular translated exponential. Dividing by the positive coordinate
density preserves this support condition. The extended group test thus has
regular support. In the Haar integral, the right coordinate Jacobian cancels
the reciprocal density. Conjugation invariance removes the orbit coordinate
from the remaining group function.

Finally multiply a regular slice test by the half-density and form its product
with an orbit test of integral one. Near zero, regularity in the fixed Lie
algebra gives regularity of the translated exponential. The product test
therefore satisfies the support condition above. Fiber integration recovers
the weighted slice test, and the separated integral gives the asserted
formula with `fixedSliceRegularDensity`. The constant in this function comes
from the ratio between group Haar measure and right coordinate measure.

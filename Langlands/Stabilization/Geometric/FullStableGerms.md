# Measured stable germs and the central height condition

This module studies products of geometric functionals in the passage to the global Levi in Arthur, *A stable trace formula III. Proof of the main theorems*, §3, pp. 39–41. It uses finite measured stable fibres as in `FullStableFibres`. The results concern local distributions annihilating the kernel of the regular germ along specified filters.

## Occurrence and height

`JointFibre` asks whether the points of a tuple of presentations occur in a single global regular stable class. `jointFibre_iff` proves that this amounts to two conditions. Each local point must occur in some such class and the assembled point must satisfy the central height condition. In the reverse direction the classes chosen separately supply a tuple of projections. Its jointness follows from the assembled point. Surjectivity of the projection parametrization gives the required class. A common point determines its projection at each place, so the class is unique.

`FibreLevel` permits each local point to be geometrically conjugate up to central translation to a point at the prescribed local height modulo the centre. For levels taken from one point on the domain, `fibre_domain` sums the local heights and transports membership across components. Thus eventual local occurrence and these eventual local level conditions suffice for eventual joint occurrence under the product filter.

## Evaluation and interpolation

Fix a regular normalization of the distribution basis. On a joint tuple with class $\delta$, `fibreReading` multiplies the stable reading by the basis scale and the character of the chosen lift offset divided by the character of the tuple offset. Its value elsewhere is zero. With Haar compatibility on the lifts, `fibreReading_restrict` identifies it on joint tuples with the full reading of the original class, by `levi_weighted`.

`fibreGerm` applies the germ functional from `GermTensor.measured` to these readings. For each set in the product filter, a test annihilated by all regular stable sums in `metClasses` has zero germ value. Restricting to a finite-dimensional test space, the intersection of these kernels is therefore contained in the kernel of the functional. Duality gives `fibreGerm_interpolate`, simultaneous finite linear interpolation using only the indicated regular stable sums. The coefficients may depend on the test space and the set.

If joint occurrence is eventual, `fibreGerm_restrict` computes the functional on every restricted `LeviQ` class as the product distribution `leviDistribution` on the original class. The proof uses equality of germs, lifts the class to the single-place span, and applies `LeviEpsilon.measured_regular`. On that image the value is independent of the linear extension used in forming the product germ. Comparison with a separately specified singular distribution still requires identifying its local coordinates and germ.

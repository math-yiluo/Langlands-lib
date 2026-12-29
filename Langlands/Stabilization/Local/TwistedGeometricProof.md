# Proof of the compact recursion on geometric distributions

`twistedGeometric` proves `TwistedGeometricStatement`. For the bottom
orbital integral, `weightedRestriction` gives linearity of the integrand.
Integrability allows addition under the integral. The assumed kernel
vanishing lets the resulting form descend by `liftQ`. A test vanishing
on the rational twisted orbit has zero integrand on every coset, as one
sees on representatives. The orbit itself is carried by the singleton
set of representatives consisting of the original point. This constructs
the geometric distribution needed in `generator`. Agreement of the
normalized orbital integrals transfers the formula to every level.

Every geometric distribution has a finite union of orbits carrying it.
Applying the generation hypothesis to such a set shows that the range
of `combine` is the whole geometric space. Its linear right inverse
therefore sends the distribution back to a finite presentation. The
difference from any given presentation is in the kernel of `combine`.
The relation hypothesis kills this difference in every weighted row.
Taking a single coefficient equal to one gives the point formula.

Equality of linear maps out of the geometric space can now be tested on
the generators. This proves the conjugation law for the dual-valued
input to `compactTheta`. Evaluate the resulting recursion at a
distribution. On a generator, uniqueness of the point recursion
identifies the value with the compact point row. The spanning property
then gives uniqueness of the linear extension.

For support, enlarge the compact set for the point row to a compact
neighborhood. If a carrying set misses all conjugates of that
neighborhood, its closure misses all conjugates of the original compact
set by continuity of inverse conjugation. Thus all generators needed
for the distribution lie in the kernel of evaluation at the given test
class. For the height law, use the kernel of the difference between
evaluation at the cut class and scalar multiplication of the original
evaluation. The common value of the multiplier on the indicated heights
and the point height law put the same generators in this kernel.

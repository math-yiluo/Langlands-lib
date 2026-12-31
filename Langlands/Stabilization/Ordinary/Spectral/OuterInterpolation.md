# Interpolating traces with separate outer and middle kernels

For the passage from ordinary characters on a level to coefficient
identities in Arthur, *A stable trace formula I*, §3, pp. 38–39 and §6,
pp. 88–89, especially (6.6), one can test a finite family of classes
using a smaller family of outer kernels. This is a derived interpolation
lemma. The measure data and traceability of the unitary classes are inputs.

`LevelKernel.sandwiches` is the complex span of projected tests obtained
by putting a middle kernel between an outer operator and its adjoint.
For `match_sandwich`, fix the outer kernel. Replace a given compression
test by one with the same actions using `same`. The finite-rank moment
lemma for a translated kernel algebra then gives a member of the middle
span with the same compressed operators at all the specified classes.
Linearity carries this equality back to the projected span.

`interpolate_sandwiches` chooses an outer operator nonzero at one class.
Its compression there has positive dimension. Prescribe the identity
scaled by the desired trace divided by that dimension, and zero at the
other classes. Compression interpolation and `match_sandwich` realize
these matrices. The matrix trace agrees with the ordinary trace, and
summing the resulting tests gives simultaneous interpolation.

`KernelRank.Factors.Realization.pairs` restricts the outer factors to
those with the additional finite left translation property. The middle
factors retain their full range. `Realization.interpolate_pairs` uses
local separation, multiplication and conjugation for the outer family
to obtain detection. It applies the preceding theorem using translation
of the middle family alone. This does not establish transfer of any of
the resulting tests.

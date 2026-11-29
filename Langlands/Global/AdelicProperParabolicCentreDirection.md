# A central Levi operator that detects relative spectral variation

Module `Langlands.Global.AdelicProperParabolicCentreDirection`.
`properParabolicCentreDirection` proves `ProperParabolicCentreDirectionStatement`.
For a proper standard parabolic \(P\) with Levi \(M\), it gives a central element \(y\) of
the complex enveloping algebra of \(M(F_\infty)\) and a complex linear form \(s\) on the
parameters of \(P\). The shift by the actual differential of the Levi parameter character
sends \(y\) to \(y+s(\lambda)1\). The linear form \(s\) is nonzero on relative imaginary
parameters.

Take the real parameter represented by the determinant of the parabolic adjoint action.
It belongs to the relative parameter space because it restricts trivially to the lift
of the ambient split centre. Its restriction to the split component of \(P\) is the sum of
the positive root restrictions with their weight-space multiplicities.
Evaluation on the defining cocharacter is nonnegative on each summand. A simple root
omitted by the proper parabolic has positive evaluation and positive multiplicity.
This gives a real logarithmic functional \(H\) of \(P\) with strictly positive evaluation
on the determinant parameter.

Lift \(H\) to the Levi character dual and realize that lift as the logarithm of a
positive split central point by `positiveCentreLogEquiv`. Take a smooth central ray
through that point by `exists_smooth_canonicalCentreRay`. Its tangent defines \(y\)
by `centralCurveEnveloping`. The character differential on this generator is
\(s(\lambda)=\langle\lambda,H\rangle\) by the time-one logarithm formula. The
generator rule for `shift` gives the claimed identity, and the imaginary multiple of
the determinant parameter witnesses nonvanishing.

The resulting direction is used to separate the varying infinitesimal characters
from a fixed cofinite ideal in the orthogonality argument of Delorme,
*On the spectral theorem of Langlands* (2023), §4, (4.6).

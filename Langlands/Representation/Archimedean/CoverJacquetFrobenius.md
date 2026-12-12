# Compact Frobenius functions on a finite central cover

Let \(J\) be a compact Levi eigenquotient of the minimal Jacquet module
and let \(\lambda\) be its split Lie algebra character. The function
\(k\mapsto J(\pi(k^{-1})v)\) is right equivariant under the compact Levi,
and its left translates come from the compact orbit span of \(v\).

`CoverJacquetEigenquotient.exists_projection_extension_on_compactOrbit`
extends \(J\) on this finite-dimensional orbit span by orthogonal projection
from the ambient Hilbert space. Composing with the Hilbert orbit map gives
continuity of the compact Frobenius function.

`CoverJacquetEigenquotient.frobeniusSectionAt` extends the compact function
using normalized induction. At `normalizedExponent`, the exponent in the
split covariance is \(\lambda\) because the parameter is \(\lambda-\rho\).
At the identity the section recovers \(J(v)\). This is the compact coordinate
construction in the Jacquet-module argument for the subrepresentation
theorem. [Wallach, *Real Reductive Groups I*, §3.8](https://doi.org/10.1016/C2013-0-10714-2)

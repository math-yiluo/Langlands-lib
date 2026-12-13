# The integrable density from two normalized wall formulas

For functions $P,N$ of $(z,t)$, `rankOneWallDensity` is given for $q>0$ by
$P(z,\sqrt q)/\sqrt q$ and for $q<0$ by $N(z,\sqrt{-q})/\sqrt{-q}$.
Its assigned value at $q=0$ is zero. Multiplying the values at $q=\pm t^2$
by $t>0$ recovers the corresponding formula.

`locallyIntegrable_rankOneWallDensity` proves local integrability for
continuous $P,N$ on the whole space with a locally finite Borel measure in
finite dimensional central coordinates and Lebesgue measure in $q$. The
bound by a power with exponent $-1/2$ gives local integrability of the
weight on the line. Pull it back along the second projection using a compact
central neighborhood of finite measure. Each half is a continuous multiple
of this weight restricted by a measurable indicator.

Assume the central measure is positive on open sets. In a product box whose
transverse interval contains zero, suppose $S$ satisfies
$S(kRf+\Delta_C f)=\lambda S(f)$ with real $k\ne0$, complex $\lambda$,
nondegenerate central form $C$ and $R=4q\partial_q^2+2\partial_q$. Suppose
also that $S$ is given on tests supported off the wall by the indicated
density for smooth $P,N$. Then `rankOneWallDerivative_eqOn_of_integral`
identifies $\partial_t P(z,0)$ and $\partial_t N(z,0)$ throughout the central
open set. This follows by applying `rankOneWallDerivative_eqOn` with the
local integrability and the two normalization identities proved here.

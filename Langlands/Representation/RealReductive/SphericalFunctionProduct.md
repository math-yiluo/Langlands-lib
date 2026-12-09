# The Iwasawa weight and the real spherical product identity

For an Iwasawa factorization \(g=\exp X\exp Y k\), `IwasawaCoordinates.iwasawaWeight`
is the function \(g\mapsto e^{\rho(X)}\). This is the weight integrated over the
compact group in `sphericalXi`.

The function `sphericalXi d` is continuous, takes the value \(1\) at the identity, and
is invariant under left and right multiplication by \(K\). The module proves the
product identity
\[
\int_K \Xi(xky)\,dk=\Xi(x)\Xi(y),
\]
with normalized Haar measure on \(K\). These are the elementary spherical function
identities for the Iwasawa coordinates and weight in `SphericalFunction`. See
Wallach, *Real Reductive Groups I* (1988), §3.6.1.

The inverse Iwasawa homeomorphism identifies the logarithmic \(A\)-coordinate of
\(\exp X\exp Y k\) with \(X\). Right multiplication by \(K\) preserves the
coordinate. Left multiplication by \(\exp X_0\in A\) adds \(X_0\), since the
abelian Lie algebra exponentiates additively. Left multiplication by \(N\) also
preserves the coordinate. The proof uses the realization of \(N\) as a contracting
subgroup of the ambient unit group and the normalization of that subgroup by
exponentials from \(A\).

Continuity follows by integrating the continuous Iwasawa weight over a compact
parameter space. The left \(K\)-invariance uses right invariance of normalized Haar
measure, and the right \(K\)-invariance holds at the level of the integrand.
For the product identity, interchange the two compact integrations and factor
each \(lx\) as \(\exp X\exp Y k'\). The weight of \(lxky\) is then the weight of
\(lx\) times the weight of \(k'ky\). Left invariance of Haar measure removes \(k'\)
from the inner integral.

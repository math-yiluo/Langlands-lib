# Proof of the boundary bijection

`lieBoundary` proves [LieBoundaryStatement](LieBoundary.md).

The representing inclusion $i$ is monic. Its geometric image is the
stabilizer of $X$ by `Lie.mem_elementCentralizer_adjoint_iff`.
For a transporter $g$ with fixed endpoint, each $g^{-1}\sigma(g)$ lies
in this image by `StableOrbit.transporterCocycle`. Lift these values
through $i$. Injectivity gives the cocycle identity and transfers local
constancy from `GaloisPoint.conjugate_isLocallyConstant`. The pushforward
is a coboundary, so its class is neutral.

By `StableOrbit.parametrization`, two transporters give the same rational
class exactly when their stabilizer cocycles are cohomologous. A change
of cochain in the stabilizer lifts to $T(\bar k)$ and conversely maps
from $T(\bar k)$ into the stabilizer. Equivariance of $i$ identifies the
two cohomology relations. This comparison gives both injectivity and
independence of the chosen class transporter.

For surjectivity, represent a kernel class by $z$. Triviality of its
image gives $g$ with $i(z_\sigma)=g^{-1}\sigma(g)$. Since the right
side fixes $X$, $\sigma(g)X=gX$ in the adjoint action. Thus $g$ is
a transporter to a fixed point, and the comparison gives the prescribed
class for that point.

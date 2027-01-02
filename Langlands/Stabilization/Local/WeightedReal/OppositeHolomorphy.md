# Holomorphy of the open-chamber opposite integral

Let $G$ be a real reductive group of inner type, $P$ a parabolic pair with
zero Levi $M$, and $\sigma$ an irreducible tempered inducing representation.
Use the opposite radical $\bar N$ for the identity cover with any one Haar
measure $dn$. Take a continuous covariant compact-picture function $f$ whose
class at parameter zero is $K$-finite. Let $F_\nu$ be `compactExtension`,
with normalized inducing exponent $\nu+\rho_P$. The integration convention
uses right multiplication by $n$ and a complex inner product linear in the
second variable.

`OppositeHolomorphyStatement` asserts that the region
$D=\{\nu:\operatorname{Re}\nu(H_\alpha)>0\text{ for all positive roots}\}$
is open, where $H_\alpha$ is the trace dual. For $g\in G$ and every
$K\cap M$-finite $z$ the function

$$\nu\longmapsto\int_{\bar N}\langle z,F_\nu(gn)\rangle\,dn$$

converges absolutely and is holomorphic on $D$. For each $\nu\in D$ one
nonzero Harish-Chandra module intertwiner to the opposite induction has
these values simultaneously for all $f,z,g$. More precisely, $f$ gives a
vector in the source module at $\nu$ and the integral pairs $z$ with the
value at $g$ of a smooth representative of its image.

This is the open-chamber part of the construction of unnormalized operators
used in Arthur, *On the Fourier transforms of weighted orbital integrals*,
§2, pp. 171–172. It follows from `temperedOppositeIntertwining` in the
Library's real group conventions. Parameter independence of the compact
action allows a fixed input $f$. The integrand at each $n$ is a constant
times an exponential of a complex linear form. Convexity of its norm gives
local integrable majorants from absolute convergence in an open set. This
statement does not continue the integral to the unitary axis or normalize
the operator there.

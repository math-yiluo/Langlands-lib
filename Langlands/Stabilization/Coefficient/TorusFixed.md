# Counting the fixed points of a complex torus

Arthur, *The Endoscopic Classification of Representations*, §3.2, printed
p. 136, argument leading to (3.2.5), `arthur-2013-endoscopic-classification`,
SHA-256 `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`.

For a finite free integral character lattice $X$ write
$T(\mathbb C)=\operatorname{Hom}(X,\mathbb C^\times)$. As in
`Langlands.Endoscopy.DualTorus`, characters have domain `Multiplicative X`.
The lattice map $\theta$ is pullback by the torus automorphism. Thus the
subgroup `torusFixed θ` consists of the characters $t$ satisfying
$t(\theta x)=t(x)$ for all $x$. Using the inverse automorphism instead
would leave the subgroup unchanged.

`TorusFixedPointsStatement` states that for $d=\theta-1$, injectivity of
$1\otimes d$ over $\mathbb Q$ is equivalent to $\det_{\mathbb Z}(d)\ne0$.
Under this condition it asks for finiteness and the exact count
$$
|T(\mathbb C)^\theta|=|\det_{\mathbb Z}(\theta-1)|.
$$
This is the lattice form of the fixed-point count used on p. 136. The
characters in question factor through $X/dX$, whose index is given by
the determinant. Taking the complex dual of a finite abelian group preserves
its order. The absolute value also removes the sign change between
$\theta-1$ and $1-\theta$. The rank-zero case gives order one.

Arthur's displayed (3.2.5) equates the reciprocal of
$|\pi_0(\kappa_G)|$ to the reciprocal absolute determinant of
$\operatorname{Ad}(\theta)-1$ on $\mathfrak a^G_{G^0}$. Applying the count
to the torus quotient on p. 136 still requires identifying which fixed
points of the quotient have fixed lifts. That identification is separate
from this statement. For example the transposition on
$(\mathbb C^\times)^2$ fixes precisely the diagonal. On the quotient by
the diagonal the ratio of the coordinates is inverted, with two fixed
values, of which only $1$ has a fixed lift.

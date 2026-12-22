# The ordinary auxiliary shift on infinitesimal parameters

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.2.8, pp. 44–45, and IV.2.1, p. 442, describe the contribution
of the auxiliary embedding to the map of parameters. We use the ordinary
case $\theta=1$, $\omega=1$. `ArchChart` specifies local coordinates for
one complex embedding at an infinite place, for the auxiliary data of
Arthur, *A stable trace formula I*, §4, p. 58. At a complex place one can
use the two choices of complex embedding separately.

## Coordinate inputs

Write $X,Y,K$ for the coordinate spaces of the source, auxiliary and
kernel Cartan duals. We use self-centralizing torus images in the two
matrix dual groups. The source torus lies in the endoscopic group over
$1$. Its map $j$ to the upstairs torus is checked against `A.embedding`.
On exponential coordinates its differential is $i:X\to Y$. The exact
sequence $0\to X\xrightarrow{i}Y\xrightarrow{r}K\to0$ is supplied.

`wc` gives the chosen local copy of $\mathbb C^\times$. Over its image in
the global Weil group we take lifts acting trivially on the endoscopic
dual group. The matrix coordinates of a lift and its image under the
auxiliary embedding are $g$ and $\zeta_1$. The ordinary quotient torus
coordinate of the pair $(\zeta_1^{-1},g)$ is $\zeta_1^{-1} j(g)$.
`exponent` specifies the two complex exponents by the identity
\[
  \exp(w b+\bar w b')=\zeta_1(\exp w)^{-1} j(g(\exp w)).
\]
Likewise `character` evaluates the kernel character on the supplied
coordinate homomorphisms `kernelNorm`. These are intended as the norm
coordinates for the chosen cocharacters. The construction of the tori,
Weil maps, lifts, norm coordinates, exponents and their compatibility
$r(b)=-\mu$ is local input. Here $\mu$ denotes the kernel character
parameter. The file does not establish existence of these data.

## Direction of the comparison

In the ordinary complement the quotient coordinate of $(y,x)$ is
$y+i(x)$. It kills the antidiagonal. The identification sends a source
parameter $x$ to $\nu=i(x)-b$ in the fibre $r(\nu)=\mu$. Conversely,
$\nu+b$ lies in the kernel of $r$ and hence in the image of $i$.
`toSource` takes the linear left inverse of $i$ there. Injectivity and
exactness prove both inverse identities. In particular `comparison` gives
\[
  [-\nu,x]=b\quad\Longleftrightarrow\quad x=\mathrm{toSource}(\nu).
\]
This is the direction used for the infinitesimal parameter of a pulled
back stable distribution, before passage to Weyl orbits.

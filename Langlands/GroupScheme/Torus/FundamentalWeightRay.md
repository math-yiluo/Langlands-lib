# A positive ray in fundamental-weight coordinates

`FundamentalWeightRayStatement` concerns a simply connected group $G$ over a
field $k$ with affine, locally finite type structure morphism. The data consist
of a torus $T$ in $G$ and a pinning over a finite Galois extension $L/k$ which
splits $T$, as in `GaloisPinningData`. Assume that the ordinary Galois action
preserves the base of the root datum. This does not require that action to fix
each simple root. Choose a finite enumeration of the root indices.

Simple connectedness gives a basis $W_j$ of fundamental weights, dual to the
simple coroots. The first assertion is the character identity
$$
  \sum_{\alpha>0}\alpha=2\sum_j W_j.
$$
The second asks for a $k$-cocharacter $\nu$ of $T$ which becomes the sum of
the positive coroots over $L$. The given inclusion of $T$ into $G$ must represent
the full dynamic centralizer of the resulting cocharacter of $G$.

In the same conclusion there are intermediate fields $E_i$ of $L/k$ and an
isomorphism $a:T\simeq\operatorname{Res}_{(\prod_i E_i)/k}\mathbb G_m$. As in
`WeilBasisCoordinatesStatement`, a bijection $e$ labels the fundamental weights
by the embeddings $\tau:E_i\to L$ over $k$, intertwines the Galois action with
postcomposition on embeddings, and realizes the weights as the corresponding
coordinates of $a_L$ on all test schemes over $L$. The exponents satisfy
$$
 \langle W_{e(i,\tau)},\nu_L\rangle=w_i,\qquad w_i\in\mathbb N,\quad w_i>0.
$$
In particular the exponent depends only on the field index. The empty family
is allowed.

The motivation is the open-cell calculation. The root sum gives the character
needed for the product of positive root values, and the exponents give one
dilation rate for each field in a lattice count. The character identity comes
from pairing with simple coroots. The positivity comes from the nonnegative
simple-coroot coefficients of positive coroots, including the simple coroots
themselves.

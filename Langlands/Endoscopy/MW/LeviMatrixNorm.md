# Compatible matrix norms for a Levi datum and its products

`LeviMatrixNormStatement` gives the torus comparison underlying the
forward correspondence in Mœglin and Waldspurger, *Stabilisation de la
formule des traces tordue I*, I.3.3, p. 60. It uses the dual torus
construction of I.1.5, p. 9. The setting is a characteristic-zero field
with a continuous homomorphism from a group with topology to the absolute
Galois group. Each maximal torus used for pinning data and its inclusion
are defined over the ground field. Chambers and root vectors may be
geometric.

Fix a `LeviChart` for $M$ in $G$, a matrix datum $D$ for the Levi and a
product $E$ at a translate by a central element of the dual Levi. Assume
the defining cocharacter of the dual Levi has image in the dual of $D$.
Let $J,H$ be groups with pinning data whose dual groups are realized by
closed embeddings with images the duals of $D,E$ respectively. An
isomorphism $f$ from the cocharacter lattice of the torus of $J$ to that
of $H$ identifies their realized dual tori by precomposition with $f^{-1}$.
These requirements are the torus and cocharacter conditions supplied by
the product and `RealizesLeviInclusion`.

There exists a `MatrixNorm` for $D$. For each such norm $N$ there is one
for $E$ whose conjugator is exactly the image of the conjugator of $N$
under the dual Levi embedding. `NormSquare` asserts that the two norm
morphisms $\xi_M,\xi_G$ satisfy
$$
f(\xi_M\circ y)=\xi_G\circ \mathrm{push}(y)
$$
for every geometric cocharacter $y$ of the Levi torus. Here `push` uses
the common torus of the adapted pinning. This is the comparison of torus
maps. Matching the twisted origins and passing to rational correspondence
require further arguments.

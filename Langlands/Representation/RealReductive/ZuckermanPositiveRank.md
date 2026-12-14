# Positive representatives in relative cohomology

The module gives a dimension criterion for positivity of the exterior pairing. Write $C$ for the cochains in the chosen degree, $Z$ for the cocycles, $B$ for the coboundaries and $H=Z/B$. The diagonal value is the real part of the cochain pairing with a chosen scalar normalization.

Suppose a subspace $U$ of $C$ is strictly positive on all its nonzero vectors. The map $B\to C/U$ is injective because the diagonal vanishes on coboundaries. If the codimension of $U$ is at most the dimension of $B$, this map is surjective. Thus one may subtract a boundary from any cocycle to put it in $U$. A nonzero class then has strictly positive diagonal. `ExteriorPairing.positive_of_subspace` applies this argument using the exterior pairing on cohomology.

Suppose now the finite cochain dimensions are symmetric about degree $q$, degree $2q+1$ has zero cochains, and cohomology vanishes outside degree $q$. The dimensions of the boundary spaces in degrees $0$ and $2q+1$ vanish. The rank formula for the differential, applied in complementary degrees, propagates this equality inward. Thus $\dim C=\dim H+2\dim B$ in degree $q$. Consequently `ExteriorPairing.positive_middle` needs only a positive subspace satisfying $2\dim U-\dim C\geq\dim H$. The criterion avoids assuming nondegeneracy of the pairing on cohomology.

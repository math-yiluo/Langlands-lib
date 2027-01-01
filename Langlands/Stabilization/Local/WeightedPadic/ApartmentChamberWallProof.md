# The intermediate Levi and the normal line of a common wall

`apartmentChamberWall` proves `ApartmentChamberWallStatement`.

For adjacent chambers choose regular points $x,y$ with normal $v$ positive
on $x$ and negative on $y$. The vector
$$
-\langle v,y\rangle x + \langle v,x\rangle y
$$
is perpendicular to $v$. Every common positive root is positive there.
Conversely, a root positive there cannot restrict to a multiple of $v$.
Adjacency gives it the same positivity test in the two chambers, so it must
be positive in both. This proves `commonFace`.

If a root vanishes on a representative of the common face but restricts
nontrivially to the Levi flat, choose its sign to be positive in the first
chamber. Its absence from the intersection implies by adjacency that the
restriction is a multiple of $v$. Thus every direction in the flat
perpendicular to $v$ kills all roots vanishing on the representative
(`in_flat`).

Use the integral face hypothesis and `intermediateApartmentLevi` to obtain
the wall group $H$ with its two inclusions. The ambient corrected twist
from `leviApartmentExtension` fixes the defining cocharacter, so restricts
to $H$. Cancelling the inclusion of $H$ identifies the torus action there.

For the line test, lift the local height of $m$ to a torus vector by
`centralApartmentPairing`. Its evaluation on characters of $H$ is zero by
`eval_comp` and `localHeight_restrict` when the image of $m$ has trivial
height in $H$. The ambient metric is invariant under the normalizer in
$H$. The kernel characterization in `centralApartmentPairing` therefore
makes the lifted vector orthogonal to the central directions of $H$.
By `center_eq_leviSpaceOf` and `in_flat`, these include the images of all
vectors of the Levi flat perpendicular to $v$. The assumed inner product
identity transfers this orthogonality to the frame height. Taking the
double orthogonal complement gives membership in $\mathbb R v$.

# Detecting matrix rays with one linear coordinate

`RootModel.ray_entry_pos` is a support condition at a standard Levi with
full split center. If entry $(i,j)$ of a vector on the ray of a signed
absolute coroot $\alpha$ is nonzero, then the difference of the $i$ and $j$
diagonal exponents has the same strict positivity tests on integral
cocharacters as the pairing with $\alpha$. Indeed, if the coordinate vanished
on every root space of this ray, its kernel would contain their sum. On a
root space with nonzero coordinate, evaluating a matrix commutator reads off
the exponent difference. Normalization of the ray and the scale in
`RootModel.absoluteRoot` preserve the sign.

`RayCoordinate` is a criterion for identifying the two root images of a
continuous homomorphism from $\mathrm{SL}_2(K)$ in a real reductive matrix
model over an `RCLike` field. Its linear functional must detect zero on the
ray space, recover the upper triangular parameter from the group matrix,
and identify the matrix exponential of each ray vector with the upper
element of that parameter.

`RayCoordinate.onto` assumes an actual root direction and a Lie algebra
closed under multiplication by scalars in $K$. One nonzero vector from a
constituent root space has nonzero coordinate and may be rescaled to realize
any parameter. The exponential comparison then gives `range_upper` by
faithfulness. In `images` the continuous linear coordinate gives a left
inverse on the upper image. Assuming the dagger exchanges the upper and
lower matrices with conjugated parameter, the Cartan involution exchanges
the two images with parameter $z\mapsto-\bar z$. The opposite image formula
now follows from `RootBases.cartan_ray`.

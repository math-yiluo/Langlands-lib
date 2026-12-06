# Coordinates of a block inclusion in a standard Levi

`AdelicBlockLeviInclusionCoordinatesStatement` identifies the image of an adelic
point of a single block under the product coordinates on the standard Levi.
In coordinate \(i\) the image is the original block point, and every other
coordinate is the identity.

The proof uses `matrixLeviPoint_leviIso` to pass to the scheme of block diagonal
matrices. In these coordinates the composite of the block inclusion and block
projection acts as the identity on the same block and as the constant identity
map on distinct blocks. The corresponding identities on test points follow
from the block diagonal embedding and evaluation at a single coordinate.

`blockLeviNormOneEquiv_blockLeviBlockInclusion` gives the same formula on the
norm-one subgroups. The proof compares each coordinate after forgetting the
norm-one condition and applying the adelic matrix identification.

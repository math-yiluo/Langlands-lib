# Connectedness for complex symmetric forms

`specialConnected` proves `SpecialConnectedStatement`. The inclusion of the
special group into matrices is an embedding, by the subgroup topology and
the open embedding of the unit group of the normed matrix ring. Its image is
`properMatrices J.val`. In the reverse inclusion, determinant one supplies the
nonzero determinant needed to regard the matrix as a unit.

`component_matrixIsometries` identifies this image with the connected component
of the identity in the set of matrices preserving the form. The identity belongs
to this set, so the component is connected. The homeomorphism onto the image
transports connectedness to the group.

For `evenSO_connectedSpace`, symmetry of the split even Gram matrix follows
from involutivity of the reversal permutation. This includes the split plane.

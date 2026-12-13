# A criterion for multiplicativity of spherical Cartan transfer

This module isolates the algebraic deduction from a comparison of spherical
functions in Kazhdan–Patterson, *Towards a generalized Shimura correspondence*
(1986), §3, Theorems 3.3 and 3.4. The comparison is a hypothesis here.

For two models of the same positive rank over a nonarchimedean local field,
`IsCartanEigenvalueComparison` requires each compatible lattice parameter in
the source to have a compatible parameter in the target giving identical
eigenvalues on corresponding normalized Cartan functions. One target parameter
must work for every Cartan index at once. Assume the integral images are
compact and open in topological groups.

`CoverSphericalModel.sphericalEigenform` packages additivity and homogeneity as
a linear form on the spherical subspace. Given a linear map bijective between
the two subspaces and matching their normalized bases, pull back the target
form. Equality on basis vectors implies equality everywhere on the source
subspace by linearity. This is `IsCartanEigenvalueComparison.on_subspace`.

Suppose the source eigenvalues separate spherical functions. For two source
functions take a preimage of the convolution of their images, using closure
and surjectivity. Its eigenvalues equal those of the source convolution by
the comparison and multiplicativity on both sides. Separation proves the
preimage equals the source convolution. Separation also gives commutativity
in the source, which transfers by surjectivity. These are the two conclusions
of `IsCartanEigenvalueComparison.transfer`.

`IsCartanEigenvalueComparison.of_linear` takes the ordinary group as source,
uses `linearSphericalTransform_injOn` to discharge separation and supplies the
map from `exists_normalizedCartanTransfer`.

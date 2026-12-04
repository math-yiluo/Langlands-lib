# Transport of torus directions across charts

`ChartCocharacterActionStatement` concerns a chart automorphism of an
integer-valued reduced building with a unit of order one. Suppose the
source and target translated charts carry a split torus and its image
under the ambient automorphism, respectively, and their chosen base
points correspond. The automorphism transports the affine slice of the
source torus to the affine slice of the image torus through the target
base point, with the corresponding real cocharacter parametrization.

The cocharacter-point formula identifies translation by a cocharacter
at an order-one unit with the class of its negative in the reduced
translation space. Equivariance transports those translations to the
target chart. The affine overlap formula transports segments between
points where the two parametrizations already agree. Closure under
lattice translations and segments extends agreement to every real
cocharacter. This also applies to the identity automorphism when two
charts carry the same torus and share a base point.

The calculation is the translation and chart-change part of
Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), §§4.2, 12.4
and 14.4.

Equivariance on the reduced building follows from `KPApartmentData.IsChartIso.smul_apply`. [Rigidity of chart comparisons](IntegerBuildingChartRigidity.md)

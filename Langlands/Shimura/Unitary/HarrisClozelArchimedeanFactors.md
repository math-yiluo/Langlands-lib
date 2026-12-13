# Associated factors of the archimedean test

Let the involutions on a finite family of one-coordinate matrix algebras
agree with the noncompact involution at the distinguished index and with
the compact involution elsewhere. `factorMeasure` transports the distinguished
and definite measures along these identifications. It depends only on the
involutions, the distinguished index and these measures. `factorMeasure_haar`
transfers the Haar and right-invariance properties when given for all of them.

`unitaryFactor` transports the distinguished unitary test and the definite
characters divided by the volumes of the respective groups. `associated_factor`
proves association with `twistedTest` for these measures. Both transport
arguments use equality elimination on the involutions.

`unitaryTest_eq_prod` evaluates the cohomological test on a tuple of matrices
as the product of those functions on unitary points having the same matrix
coordinates. Apply `unitaryTest_apply_product` to the inverse product chart,
isolate the distinguished factor in the finite product, and identify the
remaining coordinates using `harrisFactorComplementPart_val_of_ne`.
Equality on the matrix entries determines each unitary point after transport.

## Origin

The factor functions and their association come from the two types of pairs
in `HarrisClozelArchimedeanTests`. The product identity combines the character
normalization in that module with the distinguished and compact coordinates
of `HarrisUnitaryProductTest` and `HarrisUnitaryCompactCoordinates`.

# Self-dual measures for the exceptional part of a block-swap integral

## Statements

`RectangleTate.semilocalMeasure` is the product of rectangular matrix measures over
the real places, the complex places and a finite set `S` of finite places.
`RectangleTate.setIntegral_rectIntegralOutside_eq_semilocal` evaluates the integral
of a function of these coordinates over the matrices integral outside `S`. When
the scalar in Tate's rectangular measure factorization is one, the value is its
integral against `semilocalMeasure`.

`setIntegral_blockSwapTwistedKernel_eq_selfDual` applies the equality to
`blockSwapTwistedKernel φ s g`. The section `φ` is spherical outside `S`, and `g`
is integral outside `S`. The additive character is trivial on the diagonal field
and has conductor zero outside `S`. Its real, complex and finite components give
the self-dual measures in the result. In the semilocal integral the kernel is
evaluated on the adelic matrix with the specified coordinates and zeros at the
finite places outside `S`. Both integrals use the Bochner integral convention,
including its value zero when the integrand fails to be integrable.

## Proof

In the split coordinates of `RectangleTate.theta`, the cutoff for integrality
outside `S` is the indicator of `offSet` in the last factor. `integral_theta`
uses the product measure and the scalar from `RectangleTateCore`. With scalar one,
`integral_prod_mul` separates the indicator from the function of the selected
coordinates. The integral of the indicator equals one by `offMeasure_offSet`.

For the kernel, decompose an adelic matrix as the sum of its selected coordinates
embedded with zeros outside `S` and a matrix supported outside `S`. On the
restricted domain the latter matrix has integral entries. The adelic kernel
is invariant under this addition by `blockSwapTwistedKernel_add_of_integral`.
`selfDual_archVolume_mul_prod_eq_one` supplies the product of the local masses
of the lattice fundamental domain. `RectangleTate.scalar_eq_one` then gives
scalar one for the self-dual measures.

## Origin

The measure comparison uses Tate's self-dual adelic Haar normalization, as proved
in `RectangleTateProof` from `mixedGaussianConst_mul_covolume_mul_prod_latticeMass`.
The block-swap specialization combines it with the spherical translation
invariance of the ordinary kernel from `GeneralLinearResidualBlockSwapArchimedeanReduction`.

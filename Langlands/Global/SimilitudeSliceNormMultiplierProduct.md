# Product images and kernels of the slice norm-multiplier maps

The component formulas in `SimilitudeSliceNormMultiplierComponents` express
both slice maps as the product of their coefficient maps followed by a common
correction. The second coordinate of the finite norm-multiplier point is the
finite multiplier, so the real scalar is a function of that target point.
Scalar points commute with the twisting element and have the same image
under the original and twisted real norm-multiplier maps.

`image_rationalNormMultiplierSliceMap_prod_eq` applies the common correction
to the product of the coefficient images. Thus it applies to any two pairs
of real and finite sets with matching images. If the corrected image is the
identity, the finite component is the identity and the real scalar is one.
`rationalNormMultiplierSliceKernelProductEquiv` and
`rationalTwistNormMultiplierSliceKernelProductEquiv` express the resulting
continuous multiplicative equivalences with the products of the real and
finite kernels. They project to the two factors, with inverse given by
pairing.

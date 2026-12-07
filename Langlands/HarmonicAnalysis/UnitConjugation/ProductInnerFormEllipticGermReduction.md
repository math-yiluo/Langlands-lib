# Reduction of the product elliptic germ identity to one factor

`ProductInnerFormEllipticGermReductionStatement` is the implication from
`InnerFormEllipticGermIdentityStatement` to
`ProductInnerFormEllipticGermIdentityStatement` at the same universe level.
Its proof, `productInnerFormEllipticGermIdentity_of_single`, uses the
reduced-trace Haar and torus Haar normalizations of those propositions.

Choose a generator of each finite separable torus field and a contracting
base-field unit for each coordinate. The even powers of the units preserve
the generators' centralizers and send the tuple to zero. The exponents vary
independently, so the eventual equality in the product proposition holds on
a rectangular tail of exponents.

The shared torus Haar measure is a positive multiple of a product of chosen
coordinate Haar measures. Transport the compatible coordinate quotient
measures along the rays, then take their product with the torus normalization
adjusted by this multiple. The product orbital distribution, multiplied by
that scalar, agrees on pure tensors with the product of the coordinate
orbital distributions on the dilated tests.

Write both tests as finite sums of pure tensors. The product matching
hypothesis and the pure tensor formula give equality of the corresponding
sums on the rectangular tail. The one-factor proposition replaces the
orbital functionals by evaluation at zero, with the appropriate sign for
each coordinate. The finite-product functional comparison carries out
these replacements, yielding the claimed signed equality at zero.

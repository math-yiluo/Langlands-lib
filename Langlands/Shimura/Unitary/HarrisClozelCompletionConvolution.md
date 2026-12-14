# Convolution over the completions at one prime

`CompletionTests K r p` consists of tuples of rational spherical functions on the local general linear groups of rank `r + 1` at the places of `K` over `p`. Its multiplication is componentwise convolution. The monoid homomorphism `completionProductHom` takes the external product as a spherical function on `LinearPoints`. `completionProduct_inv` shows that inversion of this product is the product of the inverted factors `invertSpherical`.

## Origin and proof

These are consequences of the coset decomposition `completionCosets` and the formula `heckeMul_apply` for convolution. Membership in the linear level is equivalent to membership at every completion, so the product of unit functions is the unit. For multiplicativity, expand the product of the finite convolution sums. The coset equivalence identifies its indexing set with the support of the product of the first arguments. The projection of a chosen coset representative can differ from a local representative by a right level factor. After inversion that factor acts on the left and drops out by `heckeFun_smul`. This identifies the summands. Inversion itself commutes with each projection, so `heckeInversion_apply` gives the last identity on representatives.

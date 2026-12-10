# Singleton coordinates for unitary eigenvalue blocks

The eigenvalue blocks of a unitary Cartan element can have different ranks. This
module identifies block angle and matrix coordinates with a dependent product
of one-factor spaces. A positive root of a rank-\(k\) block corresponds to a
collision root at zero in the rank-\(k\) singleton angle space. In the full
product, its direction has support in just that block.

The block linear Vandermonde factors into the linear Vandermondes of the
singleton spaces. The proof splits the product over the sigma type of roots
and rewrites each positive-pair product as a filtered product. In particular,
nonvanishing of the block Vandermonde is equivalent to regularity in every
singleton space.

On a product of functions smooth on open sets in the individual angle spaces,
the block collision derivative is the product of the singleton collision
derivatives. The linear chain rule transports the directions to the dependent
product, where `iteratedFDeriv_pi_product_of_sigma` evaluates the derivative
with the separate block enumerations.

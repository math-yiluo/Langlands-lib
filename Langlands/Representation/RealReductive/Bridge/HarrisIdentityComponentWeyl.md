# Compact Weyl group in multiplier-one Harris coordinates

The multiplier-one chart identifies the compact Cartan subgroup with the diagonal torus of the product of signature unitary groups. To calculate its centralizer, fix one coordinate line at one place and use the torus element with entry \(-1\) on that line and \(1\) on all other lines. Commutation forces all off-diagonal entries meeting that line to vanish. Applying this argument to each line gives the diagonal torus as the centralizer.

The chart then transports the normalizer permutation homomorphism, whose kernel is the diagonal torus and whose image consists of the signature-preserving permutations. The multiplier-one group is connected, so the kernel of compact Weyl conjugation is precisely this torus inside the normalizer. Taking the quotient gives `harrisIdentityComponentCompactWeylEquiv`.

Each normalizer matrix is supported on the graph of its coordinate permutation. Inverse adjoint conjugation therefore permutes the angles by that permutation. Reindexing the sum defining a torus form gives the inverse permutation on its coefficients. In angle coordinates forward adjoint conjugation is a product of permutation matrices, so its real determinant is the product of their signs.

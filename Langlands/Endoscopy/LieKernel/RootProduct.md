# Product of the changes on rational root pieces

`part` groups the weights into the zero piece, one piece containing all asymmetric orbits, and one piece per symmetric orbit. Only zero and the roots can support nonzero vectors. The assignment is invariant under Galois and under negation, so the rational pieces form an orthogonal direct sum for both forms.

For each pair of distinct opposite orbits, order the two orbits and multiply the coordinates in the first by the ratio of the two $a$-data, leaving the second unchanged. Galois equivariance and nonvanishing give a rational automorphism of the asymmetric piece. The two opposite multipliers have product equal to the ratio, so expanding over opposite weights identifies the diagonal values for the two forms. Thus their Weil indices on this piece are equal.

`Splitting.change` applies the orthogonal product formula twice. The zero piece is the subspace characterized by vanishing of the root coordinates. The restricted forms are nondegenerate there, giving both absolute values by the modulus theorem for the Weil index. Cross multiplication leaves precisely the signs of `symmetric_change` over the filtered set of orbits. The proof does not require a choice of positive roots or any cancellation by division.

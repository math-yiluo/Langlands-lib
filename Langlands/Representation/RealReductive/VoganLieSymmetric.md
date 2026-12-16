# Weight coordinates for a symmetric pair

Let $j:Q\to L$ be a complex Lie algebra homomorphism and let $H$ be a
split Cartan of $Q$. `SymmetricWeightBasis` consists of the split Cartan
condition and data extending a `WeightBasis` $B$ of $Q$. The left block of
the basis of $L$ is $j(B)$, and the right block consists of simultaneous
weight vectors for $j(H)$ whose pairwise brackets lie in $j(Q)$. This is
the part of a symmetric pair decomposition needed for adjoining the
complementary directions to an opposite Borel. The right block may have
higher weight multiplicities or contain zero weights.

The concatenated weights give the adjoint action on the basis and its
coordinate functionals. This follows on the left by bracket preservation
and on the right by hypothesis, then on coordinates by testing on basis
vectors. In particular one gets `IsRealAdBasis` at any element with real
weight values. By the derivation identity any nonzero coordinate of a
bracket of basis vectors has weight the sum of their weights. The right
coordinates vanish on $j(Q)$ by testing on $B$.

The linear map `proj` to $H$ keeps precisely the left zero-weight vectors.
These vectors come from $H$ by the split Cartan condition. A Cartan element
has only zero-weight coordinates in $B$, so the projection is a left
inverse on $H$. Opposite root vectors belong to the span of basis vectors
with nonzero weight, so their images under $j$ project to zero.

This is an internal construction using the split Cartan weight-space
lemmas of `CenterBorelWeightBasis` and `BorelIndependence`.

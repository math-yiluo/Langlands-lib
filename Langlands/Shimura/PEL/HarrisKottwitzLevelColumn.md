# A closed real column at finite level

`AutomorphicTensorFactors.archimedeanHilbertSlice` fixes a vector \(q\) in the finite
factor and sends the archimedean factor into the automorphic Hilbert space
by \(u\mapsto u\otimes q\) and the given tensor realization.
`columnMap_injective` applies a finite-factor linear functional with value
one on \(q\). The closure of the range is `hilbertColumn`.

For a nonzero level-fixed \(q\), `hilbertColumn_properties` proves that this
closed subspace lies in the original summand, is invariant under the real
norm-one action, and is fixed by the finite level. Its simultaneous
archimedean compact-finite and finite adelic smooth part is the range of
`archimedeanHilbertSlice`.

The proof uses absolute irreducibility of the finite level module to
realize \(v\mapsto \ell(v)q\), with \(\ell(q)=1\), by a level Hecke element.
The inverse finite scale twist is trivial on the compact level. A vector
in the level-fixed part of the algebraic tensor product has all of its
finite coefficients in the level module, as seen by expanding in a
basis of the archimedean factor. The integrated Hecke operator therefore
sends such vectors into the column by tensor contraction. Level averaging
and density extend this image inclusion to the Hilbert summand. The
operator fixes the column pointwise and commutes with the real
norm-one action. Its image is fixed by the finite level.

This is a tensor realization of the real factor for the spectral
argument in Kottwitz (1992), proof of Lemma 4.2.

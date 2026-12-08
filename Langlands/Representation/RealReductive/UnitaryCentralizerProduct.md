# The product group of the diagonal unitary centralizer

`unitaryProductBlockEmbedding` assembles the diagonal blocks in each factor.
It intertwines the ambient adjoint with the product of the signature adjoints of the
blocks. The trace of a product is the sum of its block traces, which identifies the
real trace pairing on the diagonal commutant.

`unitaryProductBlockCentralizerEquiv` uses this embedding to identify the unitary
group of the product involution with the centralizer of the diagonal element.
A centralizer element and its inverse each have block diagonal matrices. Their
blocks multiply to the identity, so they give inverse units of the block algebra.
The intertwining of adjoints gives the unitary equation. Continuous extraction of
matrix blocks gives a continuous left inverse on the matrix algebras. The resulting
topological embedding induces an embedding on units, so its bijective restriction
to the unitary centralizer gives a group homeomorphism.

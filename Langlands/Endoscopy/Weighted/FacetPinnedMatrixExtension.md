# Pinned Lie matrices along a splitting field embedding

Let \(G\) be an affine group over \(F\), with a split pinning over \(l\).
For a Chevalley model of this pinning and a tower \(F\to l\to K\),
`pinnedMatrixExtension` represents \(\operatorname{Lie}(G)(K)\) by
matrices over \(K\). It is the scalar extension of `pinnedLieMatrix`
in the following sense. The map first identifies the Lie algebra with
that of \(G_l\) tested on \(K\), then takes the differential of the inverse
pinned isomorphism and applies the Chevalley matrix representation.
`pinnedMatrixExtension_map` proves that on a vector defined over \(l\)
this gives its original pinned matrix with the field embedding applied
to each entry. This follows from naturality of the Lie kernel comparison,
the differential and the matrix map. The map preserves brackets for
\(G\) locally of finite type, by compatibility of the kernel comparison
with brackets and the Lie homomorphism into the general linear group.

The remaining lemmas recover units from the integral matrix pairs of
`FacetRootMatrixPropagation`. Here \(K\) is a separable closure of a
nonarchimedean local field \(F\). Suppose \(x,z\) are the generic and
residue matrices of an integral matrix. Suppose \(c x,d z\) also arise
from an integral matrix and \(d z\ne 0\). `CommonMatrix.recover` divides
corresponding entries at a position where \(z\) is nonzero. It gives an
integer with generic value \(c\) and residue \(d\). The residue is nonzero,
so the additive valuation of \(c\) is zero. `CommonMatrix.ord_eq_zero_of_smul`
records this conclusion.

For a finite Galois splitting field \(l\) with compatible valuation and
embedding into \(K\), `localFieldOrder_eq_zero_of_embedding` transfers this
conclusion back to \(l\). Apply `le_embedding_valuation_iff` at threshold
zero to the scalar and its inverse. The ramification index leaves that
threshold unchanged, and the two orders in \(l\) are negatives of each other.

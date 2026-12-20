# Embedding the endoscopic toral pairing by a perfect pairing

`Langlands.Endoscopy.Tempered.matrixWeilData` uses a linear algebra
construction to apply `traceWeilData` in the direct calculation of AGIKMS,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Appendix D.5.

`ToralEmbedding.size` adds the trivial, quadratic and middle line counts.
`ToralEmbedding.Triangle` records a decomposition with a prescribed toral
dimension, symmetry of the pairing and the two vanishing conditions on
the opposite summands. In `ToralEmbedding.triangle` the prescribed
dimension is the sum of the three line counts. Indeed, the
quadratic algebra has dimension two and its trace-zero subspace has
dimension one, by surjectivity of the trace and rank-nullity. In every
endoscopic pattern the source count is the sum of the two endoscopic counts.
`MatrixTrace.realizes` provides triangular presentations of the two
endoscopic factors. `ToralEmbedding.product` groups the two toral summands
together and likewise groups the upper and lower summands. Transport by the
given linear isometry yields a triangular decomposition of the endoscopic
space with toral pairing $b$ on a space $S$ of dimension $r$.

On the source side `triangularWeil` gives a perfect pairing $p:U\times W\to F$
between the opposite summands. They have the same dimension, so the bound
$\dim V\ge 3r$ gives $\dim W\ge r$. Choose a linear injection $j:S\to W$
and a linear left inverse $a$. Use the perfect pairing to define $l:S\to U$
by
$$
p(l(s),w)=b(s,a(w))/2.
$$
The vector with source coordinates $(0,l(s),j(s))$ pairs with the
corresponding vector for $t$ by
$p(l(s),j(t))+p(l(t),j(s))=b(s,t)$, using symmetry of $b$ and vanishing on
each opposite summand. This supplies the linear map required by
`traceWeilData`. Its conclusion gives all the asserted numerical data.

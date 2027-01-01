# Simultaneous unitary embedding choices

`LateMokEmbeddingsStatement` supplies `PacketTable.SimpleLifts.Base.Embeddings`
for the unitary case of `LateFinite`. The source is the choice of the
ambient datum and the data of the summands in Mok, *Endoscopic
classification of representations of quasi-split unitary groups*,
Proposition 8.3.1, pp. 236–237. The statement is a derived arithmetic
step in the standard image convention of `Index.Param`.

Fix simple lifts and auxiliary places over the base in `LateFinite`,
with number fields in `Type`. Assume the upper field is totally complex
and quadratic over the given totally real field, and the involution of
the lifts is CM conjugation. For a unitary key the required family of
embedding data exists. In addition one may prescribe local embedding
characters simultaneously at any finite set of nonsplit places.
`Late.EmbeddingValues` records continuous characters at the selected
upper places satisfying `Late.CMRestrictionAt` for the indicated sign.
`Matches` requires the sign, equality of the local components and
unramifiedness outside the selected places, allowing additional
ramification over ramified primes of the extension for negative sign.

Write $e(n)=(-1)^{n-1}$. For ambient degree $N$, block degree $N_j$,
generic rank $m_j$ and Arthur length $d_j$, the embedding signs are

* $1$ for the ambient datum,
* $e(N)e(N_j)$ for the simple block,
* $e(N)e(m_j)e(d_j)$ for its generic factor.

Indeed the datum of degree $n$ has parity $\kappa e(n)$. These choices
put all simple blocks in ambient parity $e(N)$ and give the same parity
after multiplying the generic parity by $e(d_j)$. The simultaneous
assertion comes from applying `LateCMEmbeddingStatement` to these signs.
The ambient normalization fixes the positive embedding sign while
allowing any locally compatible character of this sign. No change of
packet through an embedding or construction of the input simple lifts
is asserted here.

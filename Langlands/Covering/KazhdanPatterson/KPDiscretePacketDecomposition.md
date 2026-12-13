# Orthogonal decomposition with prescribed representation data

This module supplies two Hilbert space lemmas for decomposing a part of
the discrete spectrum defined by local isotypicity and scalar actions.

## Selecting the irreducibles

`Langlands.KazhdanPatterson.exists_orthogonal_packet` applies to a
norm-preserving group representation on a complex Hilbert space. Let $P$
be a set of closed irreducible subrepresentations. Suppose membership
passes from $X$ to an irreducible $Y$ whenever a bounded intertwiner on the
ambient space maps $X$ onto $Y$ and preserves norms on $X$. For each
$V\in P$ there is a pairwise orthogonal subset $A\subseteq P$ containing
$V$ such that every member of $P$ lies in the closed sum of $A$.

The proof uses `Langlands.Analysis.exists_orthogonal_irreducible_family_mem`
to decompose the entire discrete part by a family $B$ containing $V$.
Take $A=B\cap P$. If $X\in P$ and $Y\in B$ are nonorthogonal,
`exists_linearIsometryEquiv_of_inner_ne_zero` with the identity operator
produces an isometric intertwining equivalence $X\to Y$. Precomposing with
orthogonal projection onto $X$ extends it by zero to the ambient space.
The projection commutes with the action by `starProjection_map_comm`.
Thus $Y\in P$.

Write $K$ for the closed sum of $A$. For $x\in X\in P$, the difference
between $x$ and its projection onto $K$ is orthogonal to $K$. It is also
orthogonal to each $Y\in B\setminus A$, since both $X$ and $K$ are.
The difference belongs to the discrete part and is orthogonal to its dense
sum, so vanishes. This proves $X\le K$.

## Transport of isotypicity

`IsKPL2RightTranslationIsotypic.map_isometry` works on the quotient
$L^2$ of `KPAdelicDiscreteSpectrum` for any of its local embeddings.
For a bounded global intertwiner $T$ preserving norms on $X$, it carries
local isotypicity from $X$ to $T(X)$. Postcompose each local intertwiner
with $T$. Norm preservation keeps a nonzero map nonzero, and continuity
of $T$ carries the closure of the sum of the old ranges into the closure
of the sum of the new ones. The local intertwiners need only be linear.

# Refining the factors in a geometric filtration

`StarSeriesRefinementStatement` gives two rules for `StarGeometricProjection.ListsFactors`, which enumerates the simple grades of an actual composition series up to permutation and equivalence. The rules address the passage from filtration pieces to the families of terms before projection in the geometric calculation of AGIKMS (arXiv 2410.13504v3, Theorem C.1.1, pp. 166–167).

* Suppose a representation has a finite filtration. For every step $k$ let $Y_{k,j}$, with $j$ in an index type $β_k$, list the simple factors of its graded piece. Then $Y_{k,j}$ indexed by all pairs $(k,j)$ lists the simple factors of the representation.
* Let $F$ be a functor between categories of smooth complex representations that preserves zero morphisms and short exact sequences of intertwiners. If $A_k$ lists the simple factors of $X$ and $Y_{k,j}$ lists the factors of each $F(A_k)$, then the pairs list the factors of $F(X)$.

The index types are finite by the witnessed bijections with the positions of the respective composition series. They can be empty, and distinct indices can carry equivalent representations. The conclusions prescribe the family with multiplicity and allow different orders of the actual grades.

# Matrix algebras for a standard block decomposition

Let $B$ be a shape of rank $n$ and $E$ an algebra over a commutative ring $R$. The relation `sameBlock` on the standard coordinates means equality of their block numbers. Intersecting it with the usual order gives `upperBlock`. Both relations are reflexive and transitive. Reflecting across the antidiagonal carries each relation to the corresponding relation for the reversed shape, by `coordinateBlock_reverse_rev_eq_iff` and reversal of the order on `Fin n`.

The algebra equivalence `blockAlgebraEquiv` identifies the product of the full matrix algebras over $E$ of the indicated sizes with the algebra supported on `sameBlock`. The construction uses the dependent block diagonal ring homomorphism, which commutes with scalar multiplication, and reindexes along `indexEquiv`. Extracting submatrices inverts it on same-block entries. All remaining entries vanish on both sides.

The equivalence `upperBlockAlgebraEquiv` restricts this calculation to upper triangular matrices in each factor and the algebra supported on `upperBlock`. Indeed, consecutive indexing adds the same offset to the two positions inside a block, so it preserves and reflects their order. The inverse in both equivalences reads the same matrix entries. These are algebraic consequences of the standard consecutive block numbering.

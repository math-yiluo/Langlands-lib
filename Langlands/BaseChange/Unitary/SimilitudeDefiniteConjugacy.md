# Conjugacy of definite real similitudes over split coefficient algebras

Let $B$ be a finite-dimensional algebra over a field $k$ with a specified real embedding. Suppose its involution becomes the definite adjoint under a real matrix chart of positive size. Let $R$ be a $k$-algebra isomorphic to a product of copies of $\mathbb R$ at that embedding.

Two similitudes over $R$ are conjugate in the similitude group if their multipliers agree and their underlying algebra units are conjugate. No regularity hypothesis is imposed.

This criterion combines the positive scalar splitting in `SimilitudePositiveScalarProduct` with `isConj_definiteUnitary_of_charpoly_eq`. The common positive scalar is determined by the multiplier and the remaining unitary factors have the same characteristic polynomial. Product coordinates allow the criterion to be applied both at a definite real place and after split restriction of scalars. The input invariants are those obtained from geometric conjugacy by `ordinaryCoordinates_of_stablyConjugate` and `upperGramPoints_of_stablyConjugate`.

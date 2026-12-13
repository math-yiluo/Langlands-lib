# Concrete coordinates of stable conjugates after restriction of scalars

`upperGramPoints` identifies points of the restriction of scalars with similitudes over $L\otimes_k R$. It intertwines the action of the Galois generator with coefficient change, and the diagonal map with inclusion of the second tensor factor. Naturality in the test algebra follows from the same argument as for `unitGroundPointsEquiv_map` in `SimilitudePrincipalRealScalars`, using the two parts of the Weil restriction equivalence.

For stably conjugate points over an infinite field $F$, pass to the algebraic closure and apply the multiplier and the underlying unit to a conjugacy equation. The multiplier equality descends by injectivity. On the unit side, put $F$ before $L$ in the tensor product using `reorderUnits`. Then `gramCancelBaseChangeAlg` identifies the extended units with the scalar extensions of the original units. `Langlands.isConj_of_isConj_tensorProduct` descends conjugacy to the algebra over $F$.

Applying this argument at the completions gives the local unit conjugacies of `upperGramPoints_of_adelicStableClass`. To obtain equality of the adelic multipliers, take coordinates in a basis of $L/k$ and compare each adele at every place. These are the algebra equations used for stable norms in the twisted fibre calculation in Clozel, *The fundamental lemma for stable base change*, Duke Math. J. **61** (1990), pp. 285–286, (6.6)–(6.11).

For principal points, `upperGramPoints_of_stablePrincipal` composes the principal map with projection to a single finite completion and passage to its algebraic closure. Descent from this field gives the algebra equations over the ground field.

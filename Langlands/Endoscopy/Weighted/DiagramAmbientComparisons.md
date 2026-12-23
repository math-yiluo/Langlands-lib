# Geometric centralizer comparisons in the ambient group

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.2,
pp. 147–149, places the centralizer Levi inside the barred group. In
§5.4, p. 153, inner conjugation aligns the pinnings for the surviving
twists. `DiagramAmbientComparisons` describes the geometric data for
the initial comparison before choosing a representative of the Levi.

The source comparison is an isomorphism over the separable closure,
with inner Galois discrepancies, respecting the endoscopic torus chart.
On the other side an embedding $j$ of the connected twisted centralizer
into the ambient barred group represents the centralizer of the specified
cocharacter $\nu$. It carries the target torus chart to the ambient pinned
torus. Each Galois conjugate of $j$ is obtained by precomposing $j$ with
an inner automorphism of its domain.

## Independence of the Levi realization

For any `DiagramStandardFace` at $\nu$,
`DiagramAmbientComparisons.iff` proves that these data exist exactly when
`DiagramCentralizerComparisons` exists for that face. In particular the
method `comparisons` provides the universally quantified comparisons in
`DiagramMatchingConstructionStatement`.

Base change carries the rational Levi inclusion $i$ to a representative
of the same centralizer functor as $j$. Uniqueness of representatives
gives an isomorphism $e$ with $j\circ e=i$ over the separable closure.
Applying Galois pullback and cancelling $j$ transports the inner
discrepancy to $e$, with the inverse conjugating element transported
through $e^{-1}$. For the converse use $j=i\circ e^{-1}$ and transport
the inverse discrepancy through $e$.

The pushforward on cocharacters determines the isomorphism between
the pinned tori. To verify the embedding equation even with a
noncommutative target, `torus_ext` writes the identity of the split
source torus as a finite sum of characters followed by cocharacters.
Evaluation turns this sum into a product, so equality on cocharacters
suffices. Composing the torus chart with the isomorphism or its inverse
then gives the required chart and coordinate equations in each direction.

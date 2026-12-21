# The action on the induced group

The norm computation in Ngô, *Fibration de Hitchin et endoscopie*, Lemma 6.6,
pp. 30–32, uses the action of a finite group on a splitting cover and on
a lattice. This module derives a scheme-level coordinate description for
the marked component calculation of *Le lemme fondamental pour les algèbres
de Lie*, Proposition 4.10.3. The action construction itself allows any group.

Let $p:Z\to Y$ be a cover with a group scheme $J$ representing restricted
units. Given a basis of a cocharacter lattice and a power $K$ of $J$ with
one coordinate for each basis vector, `UnitRestriction.inducedAction`
combines a deck action $\sigma$ and a lattice representation $\rho$. In
column notation its effect on a unit $u$ with cocharacter $n$ is

$$
 u\otimes n\longmapsto (\sigma(g^{-1}))^*u\otimes\rho(g)n.
$$

`PowerCoordinates.column_matrix` proves the matrix rule by projecting
to each coordinate and expanding $n$ in the basis. Applied to the basis
columns this gives the identity and composition formulas for `matrixAction`.

`UnitRestriction.deckMap_points` identifies the comparison of representing
groups used to define `deckMap` with pullback of units along the deck map
on the cover factor of the test. The two maps of fiber products agree by
checking their projections. Pullback reverses composition, so using the
inverse deck transformation gives the left action `deckAction`. Finally
`sheetValue_deck` identifies evaluation of the translated unit on a lift
with evaluation of the original unit on the corresponding translated sheet.

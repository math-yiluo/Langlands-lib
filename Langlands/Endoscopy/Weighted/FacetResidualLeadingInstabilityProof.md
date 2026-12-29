# Residual instability of leading terms on toral orbits

`residualLeadingInstability` proves `ResidualLeadingInstabilityStatement`,
the toral-orbit form of the implication from Waldspurger, *Endoscopie et
changement de caractéristique*, Lemma 3.3, described in `FacetNilpotentLeading`.
The proof uses matrix representations and weighted reduction.

## Common matrices

`Leading.matchedWordMatrices` realizes the ambient pinned datum with its
simple labels over a field in a universe containing both field universes.
It chooses integral simple-root data there once. The two applications of
`Leading.dataFor` keep the same integral divided powers. The two character
lattice identifications then give the same weights, and `Leading.dataFor_word`
identifies the integral matrices for every prescribed word. In particular
the two models in `FacetLeadingModels` use compatible root vectors even when
the word introduces a sign.

## Contraction

`residualLeadingInstability_of_matchedWordMatrices` first passes to the
ambient charts by inserting zero root coordinates. The local matrix is
conjugate to a diagonal matrix whose entries have depth strictly greater
than the lattice depth. The row and column weights account for the shift
in each root coordinate in the graded reduction. A product of scalar shifts
of the local matrix vanishes by diagonalization. Its reduction is a power
of the residual matrix since every diagonal eigenvalue reduces to zero.
The representation restricts to the smaller residual group with injective
differential. The contraction criterion in `FacetNilpotentContraction`
therefore gives the cocharacter in that group over the algebraic closure.

The proof uses the good characteristic and rank bounds for contraction.
It retains the transport, position and denominator hypotheses of the
statement, although the matrix comparison works without them. It makes
no nilpotence assumption on the original vector and does not descend the
cocharacter to the finite field.

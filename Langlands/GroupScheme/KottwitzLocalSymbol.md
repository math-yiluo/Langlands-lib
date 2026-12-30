# The norm test for the finite quadratic symbol

`KottwitzHilbert.relative_finite` writes the relative sign of two
number-field diagonals at a finite place using `normSign` on their
images in the valuation completion.

The binary norm test is invariant under field isomorphism by transport
of the two variables. Over a local field in universe zero this sign is
`LocalClassField.hilbertSymbol` by its norm criterion. For an arbitrary
characteristic-zero nonarchimedean local field, pass to `Shrink` with
the transported valuation and topology. By
`KTheory.hilbertNormResidue_ringEquiv`, the arithmetic symbol maps to
the arithmetic symbol on this small field. There
`KTheory.hilbertNormResidue_quadratic` identifies it with the norm-test
symbol. The cast of a sign into a characteristic-zero field determines
it, giving `sign_hilbertNormResidue`.

The finite arithmetic symbol is computed on the absolute-value
completion. `KTheory.algebraMap_finiteHilbertSymbol` identifies its
image there. The algebra equivalence
`relativeFinitePlaceCompletionAlgEquiv` with the valuation completion
preserves the norm test and commutes with the ground-field embeddings.
Finally `coefficient_map` shows that the convention for zero entries
and the negation on nonzero entries commute with those embeddings.
Applying these identifications to each factor gives the result.

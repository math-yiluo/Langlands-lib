# Vanishing of special unitary relative coboundaries for equal Casimirs

`specialUnitaryEqualCasimirCoboundaries` proves
`SpecialUnitaryEqualCasimirCoboundariesStatement`. This is the relative
coboundary conclusion of Vogan–Zuckerman (1984), Proposition 5.4(c).

`specialUnitaryDifferential_eq_zero_of_equal_casimirs` takes the two
positive forms and their skewness properties as hypotheses. The equal
Casimir eigenvalues make the relative Laplacian zero. Positivity for the
tensor form makes the four off-block wedge operators vanish on each
relative cochain. The degree-zero Laplacian identity uses the contraction
after the wedge.

For a tuple of off-block matrices, their pairwise brackets are block-diagonal,
so the bracket terms of the Chevalley–Eilenberg differential vanish on a relative
cochain. The action terms are the sum of the four wedge operators. The
differential therefore vanishes on all off-block tuples. The alternating
differential is a relative cochain, so horizontality identifies its value
on any tuple with its value after applying `specialUnitaryOffBlockProjection`
to every argument. This projection subtracts the block-diagonal part.

For `specialUnitaryEqualCasimirCoboundaries`, the finite-dimensional
unitary trick provides the form on `F`. The vanishing differential gives
zero coboundaries in positive degrees. Degree zero has zero coboundaries
by definition.

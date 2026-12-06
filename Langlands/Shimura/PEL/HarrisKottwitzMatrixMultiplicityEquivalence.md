# Equivalence of matrix multiplicity realizations

The multiplier-one signature product from Kottwitz, *On the λ-adic
representations associated to some simple Shimura varieties* (1992), Section 1,
printed p. 655, separates the distinguished factor from the compact complement.

`HarrisMatrixMultiplicityEquivalenceStatement` compares two signature matrix
Hilbert realizations that are unitary on the compact complement. Fix an
irreducible unitary matrix type of that complement with nonzero multiplicity in
both realizations. A bounded intertwining equivalence of the distinguished
multiplicity actions exists exactly when one exists between the original
actions.

In the forward direction, `isotypicHilbertEvaluation` identifies each full
realization with a finite Hilbert sum of copies of its multiplicity space.
The product action applies the distinguished action in each coordinate and the
compact matrix type across coordinates. A distinguished intertwiner extends
coordinatewise to an intertwiner of these product actions. Conjugating by the
two evaluation isometries gives the full equivalence.

In the reverse direction, a full intertwiner and its inverse preserve the
multiplicity equations when applied coordinatewise. The resulting bounded
linear equivalence of multiplicity spaces commutes with the distinguished
action by the original intertwining equation.

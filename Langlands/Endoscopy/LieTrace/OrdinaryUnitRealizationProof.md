# Realization of ordinary unit rows in characteristic zero

`ordinaryUnitRealization` proves `OrdinaryUnitRealizationStatement` with
threshold `ordinaryRegularBound n` for cocharacter rank at most $n$.
The proof passes from the two prescribed reductive integral models to
the common parameter diagram as follows.

1. Identify the separable closure of the local field with the algebraic
   closure in the ordinary context. Convert pinned duality to the two
   pinned dual group realizations. `HasPinnedDualGroups.exists_unramified`
   supplies a finite unramified quotient for their joint action and a
   pointed datum realizing the context.
2. The ambient datum is the integral datum of the original pinning. Its
   perfect root datum pairing identifies the character lattice with the
   dual of the cocharacter lattice. A basis of the latter identifies the
   dual with a lattice of the same rank. This gives the required character
   rank bound.
3. Take the Euclidean frame `frameEquiv` of the ambient action. The
   endoscopic root subsystem uses the same character lattice, so the
   same frame serves as the endoscopic linear identification.
4. Choose `RowModels` using `RowModels.nonempty`. The two integral models
   in the resulting local data are definitionally the given ones. The
   models supply goodness. `RowModels.rows` gives the two orbital integral
   comparisons for each row, using the trivial twist and cocycle, the
   absolute normalization at regular reduction, and the prescribed measures
   and unit functions.

This proves the local realization used in `ordinaryUnit_of_realization`.
The comparison with an ordinary pair over the Laurent series field is a
separate hypothesis there.

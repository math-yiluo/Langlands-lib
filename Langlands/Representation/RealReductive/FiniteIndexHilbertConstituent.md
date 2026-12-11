# Hilbert constituents with prescribed central character

`HilbertRepresentation.finiteIndexHilbertInduction` packages the coordinate
action from `FiniteIndexHilbertInduction` as a jointly continuous Hilbert
representation for an open finite-index normal subgroup \(H\) of \(G\).

`HilbertRepresentation.exists_finiteIndexHilbertConstituent_of_centralCharacter`
starts from an irreducible unitary representation of \(H\) and a character of a
central subgroup of \(G\) agreeing with the inducing action on the intersection.
The common eigenspace construction in `FiniteIndexInductionCentralCharacter`
gives a closed irreducible invariant subspace of the induction. Reindexing the
cosets by a finite ordinal gives a linear isometric equivalence to a subspace in
the universe of the inducing Hilbert space. Transport along this equivalence
preserves unitarity, irreducibility, and the prescribed central character.
The inverse equivalence followed by inclusion gives a closed isometric
embedding back into the induction.

`HilbertRepresentation.exists_originalConstituent_of_finiteIndexInducedEmbedding`
applies `FiniteIndexInductionOriginalConstituent` to the closed range of such an
embedding. Pulling back the constituent along the embedding realizes the
original inducing representation on a closed invariant subspace of the
restriction to \(H\).

`HilbertRepresentation.memLp_coefficient_of_finiteIndexInducedEmbedding`
identifies each matrix coefficient with one on the induction via the
embedding. `FiniteIndexInductionCoefficients` then transfers square
integrability from the inducing coefficients for the subgroup measure.

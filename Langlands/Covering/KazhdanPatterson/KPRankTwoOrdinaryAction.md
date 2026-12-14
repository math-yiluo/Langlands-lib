# Spherical words on the ordinary quotient

This module connects the local character calculation with the ambient compressions in `KPRankTwoOrdinaryMomentsStatement`.

For an irreducible closed invariant subspace with spherical vectors at each outside place, `generalLinearL2SphericalHeckeCharacter` gives each local character. The inclusion of the smooth vectors intertwines the local action with the Hilbert action. Thus `heckeOperator_occurrence` identifies the integrated operator on fixed vectors with that character. The invariant form induced by the Hilbert inner product gives Hermitian parameters by `character_pair_of_form`. Applying the operator norm bound to a nonzero fixed vector bounds the trace uniformly by `ordinaryBound` at that place.

An operator commuting with the action commutes with the Hecke integrals by integrability and linearity, hence with the whole word. In particular this holds for orthogonal projections to closed invariant subspaces. On the discrete part it allows the compression of the composite to factor as the product of compressions. The trace-class ideal property proves `discrete_word_traceClass`. The lemmas `tcDisc` and `traceDisc` identify the two presentations of the rank as $2$ and $1+1$.

For each irreducible summand the projected image of the given operator is still fixed outside the exceptional set. If nonzero it supplies a spherical vector at every such place. Applying the scalar formula successively gives `coeff_word` by homogeneity of the operator trace. A summand lacking these spherical vectors has zero compression and hence zero coefficient by `coeff_zero`.

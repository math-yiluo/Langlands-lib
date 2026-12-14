# Finite spectra from character spans

The local spectral comparison in J.-P. Labesse, *Fonctions élémentaires et lemme fondamental pour le changement de base stable*, Duke Math. J. 61 (1990), §5, Proposition 9, pp. 527–528, motivates this algebraic preparation for `SimilitudeFiniteSectorTraceReplacement`.

`SimilitudeOrdinaryTerm` packages an irreducible admissible lower representation. The spaces `similitudeOrdinarySpan` and `similitudeCyclicSpan` are the complex spans of the corresponding ordinary characters and the twisted characters of `SimilitudeCyclicTerm`, respectively. Both use the Haar measure giving the hyperspecial subgroup volume one.

`exists_pairwise_expansion` selects a linearly independent subfamily with the same span and restricts an expansion to the finite support of its coefficients. Distinct indices in that support cannot be related by a relation implying proportionality. This works also for the empty support.

`exists_normalized_spectrum` applies the lemma separately to the two spans. Equivalent lower representations have identical characters. For the upper terms the relevant equivalence is between restrictions to the upper group. The semidirect product conjugation identity makes each generator into a twisting isomorphism (`SimilitudeCyclicTerm.twistEquiv`). By `exists_twistedDistribution_eq_smul_of_equiv`, the twisted characters on equivalent irreducible restrictions are proportional even when the equivalence does not preserve the generator. The selected families therefore satisfy both inequivalence conditions. Irreducibility and normalization come from the terms themselves. Evaluating the two distribution identities gives the required sums on all local test functions.

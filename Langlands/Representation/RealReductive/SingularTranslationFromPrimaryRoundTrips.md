# Singular translation from primary round trips

`GKModule.ofHilbertRepresentation` packages the compact action and complex Lie algebra
action on the smooth compact-finite vectors of a Hilbert representation. For a finite-dimensional
representation, the packaged space is finite-dimensional by its injection into the Hilbert space.
`hasSpecifiedInfinitesimalCharacter_of_hilbertParameter` identifies a scalar action given by a
compact Cartan parameter witness with the action on this canonical module.

`exists_unitaryLimitOfDiscreteSeries_of_primaryRoundTrips` assumes a regular discrete-series
seed at λ + 2ρ with its compact lowest K-type and scalar central action. The finite factor
has lowest weight −2ρ and a Cartan-involution operator preserving the lowest weight line.
The joint generalized eigenspace at λ has compact highest-weight multiplicity one by
`CompactCartanTranslationNonzero`. Its irreducibility follows from
`HarishChandraTranslationPrimaryNoetherian` under the primary round-trip hypothesis on its
irreducible quotients. The assumed positive invariant Hermitian form then gives an irreducible
unitary Hilbert model by `SingularTranslationGlobalization`. This model realizes the full
joint generalized eigenspace required by `IsLimitOfDiscreteSeries`.

The argument combines the compact lowest K-type computation and the round-trip method
in Knapp, *Representation Theory of Semisimple Groups* (1986), Lemma 10.49 and
Theorem 10.50. The Lean implication takes the primary round-trip property and
unitarizability of the translated block as hypotheses.

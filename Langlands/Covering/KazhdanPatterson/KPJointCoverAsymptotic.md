# Simultaneous factorization of the covering periods

In a `CoverPeriodModel`, `WordRows` records continuous evaluation rows for the
left factors $W_l S$ of every mixed word, a single row for the right factor $T$,
and commutation of $T^*$ with the genuine discrete projection. Here $W_l$ is
the product of the tame operators associated with `tameLetters l`.

`exists_wordRows` constructs these data from compactly supported continuous
convolution tests for $S$ and $T$. It obtains the right row once from the
continuous diagonal for $T$. For each word, `jointTameOperator_test` gives a
compact test for the new left factor and the same diagonal argument gives its
row. Commutation follows by integrating translations and taking adjoints.
`WordRows.factorization` uses associativity to factor $W_l(ST^*)$.

`WordRows.spectralAsymptotic` assumes a `JointCoverPresentation` and checks
$ST^*$ only against its empty-word test. Since the empty word acts by the
identity, this identifies the operator in the presentation. Left multiplication
preserves trace class on genuine discrete input. Applying the cutoff limit of
`KPJointCoverPeriodSplit` to the resulting factorizations gives the asymptotic
of the full scaled covering periods with exactly the discrete term in the
presentation. This deduction assumes the asymptotic of the scaled complementary
row integrals with zero discrete term. It requires measurable compact cutoffs
whose omitted ordinary measure tends to zero.

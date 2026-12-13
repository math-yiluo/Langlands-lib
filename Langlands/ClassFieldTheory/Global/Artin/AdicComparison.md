# Two models of a finite completion

For `v : Langlands.Global.FinitePlace K`, `adicComparison v` is the canonical
ring equivalence from the completion for the adic absolute value to
`Langlands.Global.FiniteCompletion K v`. It is continuous in both directions,
identifies the closed unit ball with the adic integers, and commutes with the
embeddings of `K`. These are the comparisons needed for adelic coordinates
and power subgroups of local units.

The equivalence and both continuity proofs use the ring and continuous
multiplicative equivalences in NYLL's `NormApproximation.FinitePlaces`.
`adicComparison_mem_integers_iff` composes the integer ring comparison of
`Completion.IntegerRingComparison` with the norm description of integers in
the absolute-value completion. On base elements the formula for the map
on the dense subfield reduces the claim to the adic embedding formula.

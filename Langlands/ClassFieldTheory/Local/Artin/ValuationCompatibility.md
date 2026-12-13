# Valuation order under a ring isomorphism

For fields with valuative relations, `PreservesValuationOrder e` means that
comparing the canonical valuations before and after the ring isomorphism `e`
gives the same answer on every ordered pair. This is the conclusion of
`Langlands.LocalField.valuation_le_map_iff` for a homeomorphic isomorphism
of nonarchimedean local fields, expressed without topology.

`PreservesValuationOrder.semilinear` installs the algebra structure given by
`e` and reverses the equivalences to give `Valuation.HasExtension`, the
hypothesis of NYLL's semilinear reciprocity law in `SemilinearNaturality`.

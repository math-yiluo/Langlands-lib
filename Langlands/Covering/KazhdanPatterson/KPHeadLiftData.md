# Identifying a linear head from its segment

The cut argument for Zou's Proposition 3.16 determines the base and length of a linear segment. `IsKPCharacterLift.of_head_data` converts these equalities into the desired lift to any specified head, assuming `AllFieldBZ.SegmentHeadSquareIntegrableStatement`.

The two equalities determine the entire segment by its constructor. After substitution the rank reindexings are identities. The uniqueness clause for linear heads gives an intertwining equivalence, and `IsKPCharacterLift.of_equiv_right` transports the relation along it.

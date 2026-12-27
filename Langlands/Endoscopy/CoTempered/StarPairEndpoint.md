# Endpoint maps from the linear part of a paired induction

`StarPairEndpointStatement` treats the removal and first-derivative hypotheses in the bounded comparison of a repeated block, motivated by Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, §7.5 and Appendix C, Remark C.1.2 and Theorem C.4.4(1).

Fix a family of tempered good-parity occurrences, a linear label and a length. Use positive rank, attached segments, support geometry with a bicontinuous field automorphism, and an actual Jacquet table. For every family occurrence containing at least two copies, assume a realized column for insertion of those two blocks at its key. At count exactly two require a table Levi and a `TableLevi.LinearProjection` for that column.

This projection tests only the linear part of the inducing data. For the unipotent radical of the table Levi and its embedded linear factor the original parabolic must contain the tested elements and project them trivially to the residual group. A nonzero coefficient from the linear inducing space to the space of the prescribed endpoint is invariant under the radical and equivariant for the linear group after the twists of `TableLevi.EndpointProjection`. These are the original half character and the inverse half character for the table Levi.

The conclusion supplies `StarPairSegment.Targets` and `TableJacquetData.EndpointMaps` for the family. In particular, one can use the projection for any member of the target packet without specifying a residual inducing representation or an embedding for that member in advance.

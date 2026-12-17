# Deriving discrete moments from labelled matching

`kpRankTwoLabelMatchingReduction` assumes `KPRankTwoLocalResidualStatement` and `KPRankTwoLabelMatchingStatement`. It proves `KPRankTwoDiscreteMomentStatement`.

Package the arithmetic and topological data as `KPTraceCoverData`. Use the Lie group model from `kpCoverPacketWords` in the matching hypothesis. Enlarge the initial finite set by both exceptional sets. Outside the union, use the tame splittings, fixed vectors and Haar measures to get the cover parameters. Extend the given orthogonal packet family to the full discrete decomposition provided by `kpCoverPacketWords`. It contains the reference summand, so matching supplies central labels for it.

Use these labels for both expansions. The cover theorem gives the continuity conditions and, for the specified local components, the manifold trace factors and trace-class word identities. For the pure archimedean subgroup, second countability follows from the finite central covering by passage to the subgroup. The Lie group chart gives local compactness. Take Haar measure on this subgroup. The trace-class assertion on anti-genuine tests now gives the ordinary decomposition and operators by the matching hypothesis.

Use `kpFinitePlace_genuine_of_isotypic` on all the given local components. In `kpOrdinaryPacketDetection`, take the reference index as distinguished and an outside place from the infinitude of finite places. For each test and label use the cover word expansion and fibre description together with the matching remainder. This gives a member of the ordinary decomposition with the desired Hecke action and positive real weight somewhere. A nonzero fixed vector in the smooth part gives a nonzero fixed vector in the original space by projecting out the subtype. Hence the detected member is outside-spherical.

The factorization clause of matching therefore applies. Use its local representations on the singleton index type `Unit`, with the common spectrum supplied by detection. Evaluate the last implication of detection at the given phase, the product of these local characters and the given manifold square trace. This proves the signed comparison.

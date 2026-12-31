# Split rank and quasi-splitness of a split torus centralizer

`Langlands.GroupScheme.SplitCentralizerRankStatement` concerns a connected
reductive group $G$ over a field and any homomorphism $i:S\to G$ from a
split torus. Suppose $j:M\to G$ represents its centralizer on all test
schemes. Then $M$ and $G$ have equal split rank, and quasi-splitness of
$G$ implies quasi-splitness of $M$. No injectivity of $i$ is needed.

This is an internal consequence of the maximal split torus theorems. It
allows a comparison of split ranks for inner forms to pass to their Levi
subgroups while retaining a quasi-split model. In particular it applies to
the centralizer of a transferred cocharacter as in
`InnerCocharacterTransferStatement`.

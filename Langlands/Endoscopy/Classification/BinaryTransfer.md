# Recovering binary weights from principal transfer

`BinaryTransferStatement` treats a tempered parameter for the split full binary orthogonal group. For its packet on the given local system, assume that the specified identity subgroup is abelian of index two, the principal relation `ECR1` holds, and `LocalSystem.BinaryTransfer` holds. The conclusion gives both the individual torus eigenlines of `BinaryLines` and the character quotient test `TemperedTests`.

## The input on twisted characters

Let $H$ denote the group of the packet, $U$ its specified identity subgroup, and $K$ a compact open subgroup of $H$ contained in $U$. The function `torusTest` is the left translate by $t\in U$ of the indicator of $K$ divided by its Haar measure, as a test on $H$ supported on $U$.

`BinaryTransfer` chooses a split coordinate, a representative $A$ of the given A-parameter and a cofinal supply of levels. Explicitly, for every open subgroup $J$ there must be such a $K\leq J$ for which the following holds for every Weil element $w$. Put $t$ equal to the torus element corresponding to $w$ by the given reciprocity candidate and the chosen coordinate. There must be a twisted general linear test matching `torusTest` at $t$ for the specified principal embedding. Its extended character value multiplied by the component index must equal the trace of the two-dimensional Weil matrix of $A$ at $w$. The level can depend on $J$ and must work simultaneously for all $w$.

This input concerns matching and the general linear side alone. The existence and evaluation of those tests remain hypotheses. Neither an eigenline identification nor a positivity assertion for a packet label occurs in this input.

## Origin

The normalization is the component index in (ECR1) of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, §1.6, p. 21. There the shift is the sum over even Arthur dimensions, so it vanishes for a tempered parameter. The split binary group is distinguished in Example 4.4.1, p. 89. The particular cofinal comparison with the standard trace and its use to recover eigenlines are a derived criterion. The principal relation alone does not assert this comparison.

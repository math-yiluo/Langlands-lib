# Transfer weights at the two kinds of positions

The scalar comparison in James Arthur, *A stable trace formula I*, §10,
Lemma 10.2, pp. 133–134, enters the rearrangement on pp. 139–140.
This construction relates the coefficients on the representative lists
of §7 to the orbit factors using the ordinary global normalization of
`Langlands.Stabilization.Coefficient.Global`. It works in the universes
of `RealizedTransfers`.

`TransferOrders.ofData` records the kernel ratio, the barred centre order
and the order of the outer automorphism group. Their weight is the ratio
divided by the two orders. `ordinary` calculates the Arthur coefficient
in these terms. For the untwisted group the centralizer of the twist
contains the whole connected fixed centre. The latter is connected by
the description of the connected component of one in the fixed centre.
Consequently the extra component order in the general formula is one.
The calculation uses the untwisted ambient group and does not require a
choice of a trivializing cochain.

`ProperTransfers.GlobalWeights` uses the global data on each actual datum
in the proper list. `RealizedTransfers.globalWeights` obtains these from
its realizing group and chosen character coordinates on both centres.
The auxiliary weight is then the Arthur coefficient by definition.
The missing proper index denotes the distinguished term. `principal`
uses three unit factors to encode its weight one.

`OrbitPositions.ofWeights` applies the calculation to the original
ambient list and to the lists on the enlarged Levis. It assumes the two
injections of positions and the Weyl order identifications. On the
ambient side the three factors must identify with the common kernel
ratio, ambient barred centre order and outer order of the pair. On the
Levi side the kernel ratio must agree by descent, and the two orders
must identify with the Levi barred centre order and the order of the
kernel of restriction. With these hypotheses the two transfer weight
identities follow by applying the numerical weight formula. This does
not establish the geometric identifications or kernel descent.

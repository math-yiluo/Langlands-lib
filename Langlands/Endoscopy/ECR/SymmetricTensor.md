# Ordered tensors in symmetric Levi coordinates

In the symmetric Jacquet calculation of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, Appendix C.2–C.3, one selects the two outside blocks together and keeps the middle block. The ordinary segment Jacquet formula supplies an ordered tensor. This module gives the elementary change of coordinates between these descriptions for arbitrary complex representations of the block groups over a commutative ring.

For three positive blocks of sizes $(d,m+1,d)$, `tripleLinear` splits off the first factor, identifies the remaining two with a binary tensor, interchanges them and reassociates. Its value on pure tensors is
$$
v_0\otimes v_1\otimes v_2\longmapsto (v_0\otimes v_2)\otimes v_1.
$$
`tripleEquiv` checks on pure tensors that this map intertwines the pullback along the inverse of `coordinates` with the external product in the new order.

When the middle has rank zero there are only two positive blocks. `doubleEquiv` first identifies the ordered tensor with the binary tensor on the outside groups, pulled back along projection. It then inverts the right unit equivalence to insert the trivial complex line of $\mathrm{GL}_0$ as the middle representation.

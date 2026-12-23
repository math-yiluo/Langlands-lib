# Realizing a paired multiset at smaller rank

Fix a table of packets and assume [tensor coordinates](TensorCatalog.md), `PacketCoordinates`, complete reducibility at the degrees of the table, and a presentation of every key by its blocks. On an ordinary tower, `OrdinaryDeterminants` requires a surjection from the ground Weil group to the character argument group of the catalogue. Along this map the determinant of any multiset must agree with the product of the determinants of its actual matrix blocks, at all elements of the Arthur source. This avoids making any arbitrary choice of identification of the two groups. No determinant hypothesis is imposed on a unitary tower.

`TensorRangeStatement` asserts [StandardRange](../CoTempered/GoodPartKeys.md) and [PairRemoval](PairRemoval.md) under these assumptions. In particular, let $x$ be a reference key and $G$ in the same family with standard degree smaller by an even nonnegative integer. Let $L$ consist of good blocks for $x$ and let $J$ be arbitrary. If

$$L+J+J^{c\vee}$$

has the degree of $G$ and, on an ordinary tower, the catalogue determinant of $x$, it occurs as the full multiset of some key at $G$. Good type is preserved on changing rank this way. One can remove a block of the chosen bad half together with its dual, or two occurrences of a good block, and obtain a residual key in the same family. The conclusion concerns realization of parameters and leaves their packet character relations open.

The statement combines the decomposition and standard representation tests of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, §1.5, pp. 19–20, with the matrix convention of Mok, *Endoscopic classification of representations of quasi-split unitary groups*, §2.2, (2.2.6), p. 12. The simultaneous formulation for a table, its determinant comparison and the [deletion criterion](PairedRemainder.md) are derived.

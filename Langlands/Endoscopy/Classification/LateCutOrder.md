# Factoring the component order of an ordered partition

`LateCutOrderStatement` identifies the integer `Late.cutOrder t` of
`LateBlockOrbits` with the product of the two lower component orders.
This is the block calculation needed to use the lower stable coefficients
in the ordinary elliptic count of Arthur, *The Endoscopic Classification
of Representations*, §4.4, pp. 192–196, (4.4.4)–(4.4.7), and Mok,
*Endoscopic classification of representations of quasi-split unitary groups*,
arXiv:1206.0882v5, §5.6, pp. 125–127, (5.6.13)–(5.6.23).

For an allowed cut $t$ of a global block family $s$, `BlockPartition t l r`
is a dimension-preserving bijection from the disjoint union of the lower
families onto $s$. It takes $l$ to the zero entries of $t$ and $r$ to
the one entries. Each family is a `GlobalPacket.Blocks` over the same
field and involution, with nonempty support. The bijection need only
preserve block dimensions, so the coefficient calculation applies also
when the embedding twists change the cuspidal labels.

Write $X(s,k)$ for `Late.components s k`. If the ambient group is
symplectic, `minusKind k` is even orthogonal, since the minus part in
the odd orthogonal dual has even dimension. In all other cases the two
lower kinds both equal the ambient kind. The asserted identity is

$$
\operatorname{cutOrder}(t)=|X(l,k)|\,|X(r,\operatorname{minusKind}(k))|.
$$

The copy index in even orthogonal type remains separate from these orders.
This calculation concerns the component groups once the ordered partition
is given. It does not identify the lower Hecke classes or their transfer values.

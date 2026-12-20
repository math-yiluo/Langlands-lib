# Selecting the two smaller standard parameters

`GoodPartKeysStatement` derives the parameter and presentation step in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §1.5, pp. 19–21 and Lemma 7.1.1, pp. 119–120. The source is `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.

## Catalog hypotheses

`RankChange G H` says that the standard degree decreases by an even number, possibly zero, in the same family with the same extension or even orthogonal discriminant. In particular the sign $(-1)^{n-1}$ in the unitary row is preserved.

`StandardRange` states the properties of the indexing by standard representations used here. They are explicit inputs in the abstract [packet table](../Classification/LocalPackets.md).

* Conjugate duality preserves dimension. When the coefficient field is the ground field, the empty sum has trivial determinant and adding a sum and its dual preserves determinant.
* An even orthogonal key with trivial determinant has split discriminant. Good type is unchanged under `RankChange`.
* The table realizes sums of summands of the prescribed type and arbitrary hyperbolic pairs at the specified group index, provided the dimension and, outside the unitary row, determinant match. The reference key fixes the required sign and determinant. The assertion concerns the range of the parameter indexing alone and makes no packet or branching assertion.

These conditions express the sign, dimension and determinant conventions of §1.5. The unrestricted paired summand allows the distinguished block to have either type.

## Conclusion

Start with a one-block [presentation](../Classification/LocalIntertwining.md). The statement selects a residual key for the good multiset of the original residual parameter and an ambient key obtained by restoring the GL block and its conjugate dual. It records the residual good parity, [deletion of other types](GoodPart.md) at each level and nonincrease of both standard degrees.

Either the new residual group is split orthogonal of degree zero and the ambient group is the split plane with a GL block of L-dimension and Arthur dimension one, or the new keys admit a one-block presentation satisfying `GoodPart` with the original one. The alternative accounts for the convention excluding a one-dimensional block adjacent to split orthogonal degree zero.

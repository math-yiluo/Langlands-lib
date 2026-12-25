# Proof of `MixedPresentationStatement`

The theorem `mixedPresentation` proves [`MixedPresentationStatement`](MixedPresentation.md), the one-block presentation used on both sides of the auxiliary induction in AGIKMS, arXiv:2410.13504v3, §7.6. The proof uses only the fields of `StandardRange` from `GoodPartKeys`, the lemma `blocks_eq_zero_of_dimension_eq_zero` from `GoodPartKeysProof` and the reindexing lemma `exists_equiv_of_map_univ_eq` from `Parameter.BlockConjugacy`.

## Selecting a key of smaller rank

The private lemma `select` produces, from a key $x$ and a multiset $L + J + J^\vee$ whose dimension is the degree of $x$ minus $2m$, a key $y$ with exactly these blocks and with `RankChange x.G y.G`. The auxiliary index in each family is determined by the degree after removing $2m$. For an even orthogonal group with target degree zero, the multiset is empty, since all blocks have positive dimension. Then `emptyDet` and the determinant hypothesis give determinant one, and the field `discriminant` gives the split index. Thus the field `range` applies also at rank zero.

## The residual and ambient keys

First `select` gives the residual key $u$ with blocks $L$ (taking $J = 0$). Its bad part vanishes: each block of $L$ has good type for the residual group of the given presentation, hence for $u$ by the field `sign`, while bad blocks have bad type.

For the ambient key, `select` adjoins $b$ and its conjugate dual, which is $b$ itself. This has the prescribed degree since $b$ has the same dimension as the original GL block. The determinant condition follows from `pairDet`, which removes a dual pair in both parameters. The two changes of rank preserve the common family (the private lemma `square`) and the good types (the field `sign`).

## The placements

To obtain the placements required by `PacketTable.Presentation`, the private lemma `goodFilter` recovers the multiset of good occurrences from all blocks. The additional pair contributes two occurrences exactly when $b$ has good type. Summing singletons over the disjoint union of the residual indices and the new indices gives the same multiset. Then `exists_equiv_of_map_univ_eq` supplies the placement bijection with its label identities. The degree computation gives the Levi balance. If the residual index is the split even index of rank zero, then $L$ has dimension zero, and the hypothesis on $\dim b$ gives the boundary condition.

# The ordinary endoscopic datum after exchange

`LocalSystem.planeAlignment` constructs `AubertFamily.Alignment` for
the ordinary Arthur plane of $\mathrm{SO}_3$ over a $p$-adic field.
It uses `OrdinaryPlane` on the current choices, closure of the current
keys, and `Swap.PlaneTwists` on the exchanged choices. The last condition
requires odd orthogonal factors on the exchanged side and equality of
the two ordered twisting characters with their current counterparts.

This is an internal step in the endoscopic comparison of AGIKMS §5.4.
`Swap.planeRepOf` supplies the representative and its quotient relation.
At zero the whole multiset is positive on both sides. At a nonzero
representative it is negative on both sides. For the whole side the
twist pulls back trivially along the ordinary catalog map. Equality of
the twisting characters gives the same property on the exchanged side.
`Side.whole_eq` identifies each whole key with its ambient key by
character rigidity. The original key of a swap depends only on its
current key, since exchanging the two special linear factors twice
is the identity on classes.

For the empty side both keys have odd orthogonal index of degree zero.
There is a unique parameter there, since all matrices on the
zero-dimensional space agree. Thus each of the two exchanged keys is
the original key of its corresponding factor. This calculation gives
the ordered keys and characters required for alignment. It does not
establish any equality of orbital integrals.

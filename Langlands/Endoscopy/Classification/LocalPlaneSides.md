# The two ordered sides of the ordinary odd orthogonal plane

`LocalSystem.ordinaryPlane_keys` identifies the parameter keys for a
specialization of the splittings in
[Atobe, Gan, Ichino, Kaletha, Mínguez and Shin](https://arxiv.org/abs/2410.13504v3),
§1.6 (pp. 21–23), used in §5.4 (pp. 102–103).
`OrdinaryPlane` requires odd orthogonal indices on both sides. For
the side containing the full multiset it requires the factor character
to pull back to the trivial character on the local Weil group.

## Equality of keys

`OrdinaryCatalog.trace_of_pullback_one` uses the
[block comparisons](LocalBlockTwist.md) to transport the matrix traces
to the common Weil group. The twist acts by the character evaluated on
the Weil element. When this scalar is one, conjugacy invariance gives
equality of the block traces.

`semisimpleParameters_base` identifies the Weil group with the subgroup
fixing the base field and applies the
[semisimplicity theorem for the table](SwapCatalog.md).
In `OrdinaryCatalog.key_of_pullback_one`, equality of block traces gives
equality of characters for the two represented parameters at a common
index. Semisimple character rigidity gives an intertwining isomorphism.
Writing its matrix exhibits the conjugacy that identifies the two keys.

## Application to the plane

`Side.whole_eq` checks the equality of indices first. Twisting preserves
the degree, and the degree determines an odd orthogonal index.
`Side.empty_odd` identifies the other index as `oddSO 0`, corresponding
to $\mathrm{SO}_1$. `Swap.phi_zero` identifies any exchanged parameter at
degree zero with the original one by uniqueness of matrices in size zero.

The [single-block splitting](LocalArthurPlaneProof.md) puts the whole
parameter on the positive side at zero and on the negative side at a
nonzero representative. Thus the whole factor in each case uses the
original key, including the same packet in the fixed table.

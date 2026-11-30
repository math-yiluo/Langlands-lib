# The rank-zero normalized segment product

The module works over a nonarchimedean local field package `F` with topological
data `T`, in the namespace
`Langlands.AllFieldBZ.Classification.SegmentProductRankZero`.

## The empty product is a line

`zeroProductLineEquiv` takes a block shape \(B\) of total degree \(0\) and any
smooth blocks. It gives a linear equivalence over \(\mathbb C\) between the
carrier of their normalized product induction
`normalizedProductInductionFunctor B` and \(\mathbb C\).

Every block of a shape has positive size, and `BlockShape.index` would send
its first coordinate into `Fin 0`. So the index type of \(B\) is empty. The
group \(\mathrm{GL}_0(F)\) is a subsingleton
(`GeneralLinear.subsingleton_of_rank_eq_zero`), so the standard parabolic
subgroup of \(B\) is the whole group. `Induction.smoothInducedTopEquiv`
evaluates at the identity, which identifies the smooth induction from the whole
group with the inducing representation. The inducing space is the tensor
product of the empty family of block spaces, and
`PiTensorProduct.isEmptyEquiv` identifies it with \(\mathbb C\).

`zeroDatumLineEquiv` specializes this to the normalized induced
representation `SegmentProductDatum.induced` of a segment product datum of
total degree \(0\).

## Irreducible representations of the trivial group

`finrank_one_of_irreducible` proves that every irreducible smooth
representation of \(\mathrm{GL}_0(F)\) has dimension one. Since the group is
trivial, subrepresentations are exactly the linear subspaces. This gives an
order isomorphism between the two lattices, so irreducibility means that the
underlying \(\mathbb C\)-module is simple, which is
`isSimpleModule_iff_finrank_eq_one`.

## Source

This is the empty-product convention of Zelevinsky (1980). In §3.1 (printed
p. 181) and §6.5 (printed p. 189), \(\langle 0\rangle = \pi(0)\) is the
identity representation of \(G_0=\{e\}\).

[Zelevinsky (1980)](https://www.numdam.org/item/ASENS_1980_4_13_2_165_0/)

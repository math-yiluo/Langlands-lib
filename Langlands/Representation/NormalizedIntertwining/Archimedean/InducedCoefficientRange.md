# The image of an induced coefficient embedding

The restriction to segment quotient images in Mœglin–Waldspurger (1989),
§I.8, pp. 633–634, is an instance of inducing maps of coefficient modules.
In the scalar-function realization, a slice condition and unipotent
invariance give a criterion for factoring through the induced embedding.

`TransferData.leviImage` is the span of products of functions in the block
coefficient images. The slice criterion uses this submodule at the identity
of the ambient group.

`TransferData.transfer_eq_of_compactSlice` recovers the scalar function from
coarse unipotent invariance and its slices at compact points.

In `TransferData.exists_factor_of_slice_mem`, the source coefficient
spaces are the compact-finite parts of the coarse blocks. Each block map
is injective on its coefficient space. The forward transfer is defined on
a space containing the coarse compact-finite induction and carries that
space into the ambient induced space, whose block shape is arbitrary.
An intertwiner into the ambient induction then factors through the induced
embedding if every function in its range is left invariant under the coarse
unipotent radical and its coarse Levi slice at the identity belongs to
`TransferData.leviImage`.

The proof uses the stability of the intertwiner's range under the compact
and Lie algebra actions. It extends the blockwise left inverses from the
coefficient images to all block functions. Their transfer maps this range
to the coarse induction. Composing with the forward transfer recovers the
original function by the inverse formula on Levi slices. Injectivity of
the forward transfer then gives equivariance of the resulting factor.

# The adelic cover in product coordinates

`RestrictedProductCocycleData.kpBlockCover` composes `kpBlockMap` with the homomorphism `coverMap` to the global cocycle extension. We use this to pass from the genuine restricted tensor to the product weights for a finite set of test places and a second finite set such as the infinite places.

Suppose the two finite blocks are disjoint. With finite coefficient group, the kernel is finite. All base coordinates of a kernel element are trivial, and only the two finite blocks can have nontrivial coefficient coordinates. When the lifted levels on the complement are open, the composite is continuous and open by the two mapping properties for `kpBlockMap` and the open quotient property of `coverMap`.

When the union is nonempty, the range is exactly the elements whose base coordinates off the two blocks lie in the prescribed levels. Put the entire global coefficient at one place in the union and read the resulting family back through the box chart. Only the underlying bijection is used, so the proof can equip the local groups with the indiscrete topology.

For genuine factors supported over the base levels off the blocks, `restrictedTensor_zero_off_kpBlockCover` shows vanishing outside this range by exhibiting a zero factor. If the factors equal one on the lifted levels off the blocks, `restrictedTensor_kpBlockCover` computes the pullback as the product of the two finite products. This follows by reducing the finite-support product to the disjoint union of the two blocks.

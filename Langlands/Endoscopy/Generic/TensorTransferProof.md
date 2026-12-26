# Product rays and orbital transfer

`tensorTransfer` uses `tensorSlices` at each index to choose the product
rows and identify their distributions for any such choice. The same
result pairs the regular slices at the base index, with weights $1\cdot 1$.

The calculation `rayProduct` expands a test as a finite sum of pure
tensors. On each summand the scalar dilation acts separately on the two
tests. The power of the dilation radius for the sum of the dimensions
splits as the product of the two powers. Substitution of the two ray
identities gives the product multiplier $zw$. This proves `CommonRay`
with the source multiplier in the hypothesis.

The two Kottwitz identities and `weilTransfer` identify the inverse of
the designated factor with the Fourier transfer factor. Substitute this
in the coset integral hypothesis. The dimension equality follows by adding
the dimensions of the two Lie algebras. `tensorFiber` supplies continuity,
commutation with scalars and the invariant fiber for the concatenated
map. The hypotheses of `orbitalTransfer` now hold for the product, giving
the transfer assertion on every pair of scaled charts.

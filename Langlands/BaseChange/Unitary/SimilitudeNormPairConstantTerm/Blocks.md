# Block-diagonal parts of parabolic similitudes

This module provides the block calculus for a standard Levi shape `P` of an unramified
unitary datum, in the antidiagonal coordinates of `SimilitudeModel`. It is the first of the
modules used for `unramifiedSimilitudeNormPairConstantTerm`.

## Block shapes

In `Langlands.GeneralLinear.BlockShape`:

- `blockStart B i` is the first coordinate of the block `i` of a block shape `B`;
  `val_index`, `blockStart_add_size_le`, `coordinateBlock_index` and
  `coordinateBlock_eq_iff` describe the coordinates of a block, and
  `coordinateBlock_mono`, `lt_of_coordinateBlock_lt` say that the block of a coordinate is
  monotone.
- `blockStart_reverse`, `val_coordinateBlock_reverse_rev` and
  `val_coordinateBlock_rev_of_eq_reverse`: reversing the coordinates `i ↦ rev i` maps the
  blocks of `B` onto the blocks of `B.reverse` in reverse order. The proof compares partial
  sums of the block sizes from both ends.

## Block-upper and block-diagonal matrices

In `StandardLeviShape`, for a matrix family `x : D.R` indexed by the components `w`:

- `blockOf P w x` is the block of the coordinate `x` in the shape `P.blocks w`;
  `blockOf_bar_rev_lt_iff` and `blockOf_bar_rev_eq_iff` express the compatibility of the
  shapes at `w` and `bar w` required by a standard Levi shape: the reversal of coordinates
  reverses the order of the blocks.
- `IsBlockUpper P x`: every entry below the diagonal blocks vanishes.
- `blockDiag P x`: the matrix keeping exactly the entries inside diagonal blocks.
- `isBlockUpper_one`, `isBlockUpper_mul`, `blockDiag_one`, `blockDiag_mul`: block-upper
  matrices form a multiplicative monoid, and on it `blockDiag` is multiplicative, since the
  diagonal block of a product of block-upper matrices is the product of the diagonal blocks.

## Compatibility with the adjoint involution

In `SimilitudeModel`:

- `adjoint_entry` computes an entry of the adjoint of a matrix in antidiagonal coordinates:
  the entry `(i, j)` at `w` is the conjugate `c_w` of the entry `(rev j, rev i)` at `bar w`,
  because the standard Hermitian form of the model is the antidiagonal matrix with entries
  one (`standardForm`).
- `isBlockUpper_adjoint` and `blockDiag_adjoint`: the adjoint of a block-upper matrix is
  block-upper, and the adjoint commutes with `blockDiag`. This uses the reversal of block
  shapes between `w` and `bar w`, and `adjoint_entry`.
- `isBlockUpper_scalarMatrix`, `blockDiag_scalarMatrix`: scalar matrices are block diagonal.
- `mem_standardParabolic_iff`: a similitude lies in the standard parabolic subgroup
  `C.standardParabolic P` exactly when its matrix is block-upper.
- `isClosed_standardParabolic`: the standard parabolic subgroup is closed, as the preimage
  of the closed product of the block-upper parabolic subgroups of the factors
  (`BlockShape.isClosed_parabolic`) under a continuous map.

Consequently the block-diagonal part of a block-upper similitude is again a similitude with
the same multiplier; this is used in the module
`Langlands.BaseChange.Unitary.SimilitudeNormPairConstantTerm.Radical`.

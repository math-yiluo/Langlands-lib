# The Levi projection and the splitting of the upper unitriangular radical

For a standard Levi shape `P` of a similitude model `C`, this module constructs the
projection of the standard parabolic subgroup onto its standard Levi subgroup, and splits
the upper unitriangular similitudes `C.N` as the product of the Levi Borel radical
`C.leviBorelRadical P = N ∩ M` and the parabolic radical `C.parabolicRadical P`. These are the
group-theoretic inputs of the decomposition `N = (N ∩ M) N_P` behind the constant-term
compatibility of Satake transforms.

## Block-diagonal parts of matrices

- `continuous_blockDiag`: taking diagonal blocks is continuous.
- `blockDiag_mem_order`: the diagonal blocks of an integral matrix are integral.
- `blockDiag_of_offBlock`: a matrix whose entries outside the diagonal blocks vanish is its
  own block-diagonal part.
- `blockDiag_eq_one_iff`: the block-diagonal part is the identity exactly when every
  diagonal block is an identity matrix.

## The Levi projection

- `G_ext`: similitudes with the same matrix and the same multiplier are equal.
- `matrixUnit_mul_adjoint`: the similitude identity `g g* = ν(g)` for the matrix of `g`.
- `isBlockUpper_of_mem`, `isBlockUpper_inv_of_mem`: elements of the standard parabolic and
  their inverses have block-upper matrices; `offBlock_of_mem_standardLevi` and
  `blockDiag_of_mem_standardLevi`: elements of the standard Levi have block-diagonal
  matrices; `standardLevi_le_standardParabolic`.
- `blockDiagUnit g`: the block-diagonal part of the matrix of a parabolic similitude `g`,
  as a unit (`blockDiagUnit_mem`, `blockDiagUnit_mem_standardLevi`). It is a similitude with
  the multiplier of `g` because `blockDiag` is multiplicative on block-upper matrices and
  commutes with the adjoint (module
  `Langlands.BaseChange.Unitary.SimilitudeNormPairConstantTerm.Blocks`).
- `parabolicLevi : C.standardParabolic P →* C.standardLevi P`: the resulting homomorphism.
  `matrixUnit_parabolicLevi`, `matrixUnit_inv_parabolicLevi` and `multiplier_parabolicLevi`
  compute it; `parabolicLevi_of_mem_standardLevi` says it is the identity on the Levi;
  `continuous_parabolicLevi` says it is continuous.

## Radicals

- `mem_N_iff`: an element lies in `C.N` exactly when its matrix is upper triangular with ones
  on the diagonal in every component.
- `mem_parabolicRadical_iff`: an element lies in the parabolic radical exactly when its
  matrix is block-upper with identity diagonal blocks.
- `N_le_standardParabolic`, `parabolicRadical_le_N`, `parabolicLevi_mem_N`,
  `leviBorelRadical_le_N`, `leviBorelRadical_le_standardLevi`: the inclusions between these
  groups.
- Assuming `[IsTopologicalRing S] [T2Space S] [NeZero n]`:
  `parabolicLevi_eq_one_iff` and `mem_parabolicRadical_iff_parabolicLevi` identify the
  parabolic radical with the kernel of the Levi projection;
  `parabolicRadical_le_standardParabolic`, `parabolicLevi_of_mem_parabolicRadical`;
  `parabolicLevi_mul_radical`: for `m` in the Levi and `g` in the parabolic radical, the
  Levi projection of `m g` is `m`.

## The splitting

- `radicalLeviPart x`: the Levi projection of `x ∈ N`, an element of `N ∩ M`;
  `radicalLeviPart_inv_mul_mem` shows that `x` is this Levi part times an element of the
  parabolic radical.
- `radicalEquiv : C.leviBorelRadical P × C.parabolicRadical P ≃ₜ C.N`, the multiplication
  map `(a, b) ↦ a b` (`radicalEquiv_apply`), is a homeomorphism. Its inverse sends `x` to its
  Levi part and the remaining radical factor; both are continuous by
  `continuous_parabolicLevi`.

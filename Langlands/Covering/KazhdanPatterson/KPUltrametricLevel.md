# Congruence neighbourhoods of the identity in `GL_r` over an ultrametric field

The module `Langlands.Covering.KazhdanPatterson.KPUltrametricLevel` constructs small open
subgroups of `GL_r(F)` with an Iwahori factorization, for a normed field `F` whose norm satisfies
the strong triangle inequality `‖x + y‖ ≤ max ‖x‖ ‖y‖` (the hypothesis `hF`). They are the
congruence subgroups used at the finite places in `KPLocalCellLevel`. All declarations are in the
namespace `Langlands.KazhdanPatterson`.

## The unit ball

- `norm_sum_lt_of_forall_lt` (theorem): the strong triangle inequality for finite sums: if every
  term has norm `< c`, `c > 0`, so has the sum.
- `unitBallSubring hF`: the closed unit ball `{x | ‖x‖ ≤ 1}` as a subring of `F`
  (`mem_unitBallSubring`). Its units are its elements of norm `1`
  (`isUnit_unitBallSubring_iff`), and it is a local ring (`isLocalRing_unitBallSubring`).
- `levelIdeal hF hρ`, for `ρ > 0`: the ideal of the elements of norm `< ρ`; for `ρ ≤ 1` it lies in
  the maximal ideal (`levelIdeal_le_maximalIdeal`).
- `norm_le_one_of_norm_sub_one_lt`, `norm_mul_sub_one_lt`, `norm_inv_sub_one_lt` (theorems): if
  the entries of `A - 1` have norm `< ρ ≤ 1`, the entries of `A` have norm `≤ 1`; the entries of
  `A B - 1` are small when those of `A - 1` and `B - 1` are; and if the entries of `g⁻¹` have norm
  `≤ 1` and those of `g - 1` norm `< ρ`, the entries of `g⁻¹ - 1` have norm `< ρ`.

## The congruence subgroups

For `0 < ρ ≤ 1`:

- `ultrametricLevel hF r hρ hρ1`: the subgroup of the `g ∈ GL_r(F)` such that all entries of
  `g - 1` and of `g⁻¹ - 1` have norm `< ρ` (`mem_ultrametricLevel`; `mem_ultrametricLevel_of_inv`
  derives the condition on `g⁻¹` from entries of `g⁻¹` of norm `≤ 1`).
- `isOpen_ultrametricLevel` (theorem): it is open, the entries of `g - 1` and `g⁻¹ - 1` being
  continuous in `g`.
- `ultrametricLevel_mono` (theorem): it increases with the radius: for `ρ ≤ ρ'` the subgroup of
  radius `ρ` is contained in the subgroup of radius `ρ'`.
- `exists_ultrametricLevel_subset` (theorem): every neighbourhood of the identity contains one of
  these subgroups.
- `map_mem_ultrametricLevel` (theorem): the image in `GL_r(F)` of an invertible matrix over the
  unit ball that is congruent to `1` modulo `levelIdeal hF hρ` lies in the subgroup.

## Iwahori factorization

- `ultrametricLevel_factor` (theorem): every `g` in `ultrametricLevel hF r hρ hρ1` is `n t l` with
  `n` upper unitriangular, `t` diagonal and `l` lower unitriangular, all three in the subgroup.
  The proof applies the elimination `Langlands.GeneralLinear.BlockShape.exists_blockLDU` (of
  `Langlands.Group.GL.PrincipalBlockElimination`) over the local ring `unitBallSubring hF`
  to the matrix of `g`, which is congruent to `1` modulo `levelIdeal hF hρ`, with the blocks of
  size one in the reversed order of `Fin r`; the three factors are invertible over the unit ball by
  `Langlands.GeneralLinear.BlockShape.isUnit_det_of_congr`, and their images lie in the subgroup
  by `map_mem_ultrametricLevel`.

## Powers near the identity

Here `𝕜` is a complete nontrivially normed field.

- `exists_pow_eq_of_norm_sub_one_lt` (theorem): if the integer `e` is nonzero in `𝕜`, there is
  `ε > 0` such that every `x` with `‖x - 1‖ < ε` is `c^e` for a unit `c`. This is the openness at
  `1` of the `e`-th power map on `𝕜ˣ` (`powerMapOpenAtOne_units`).
- `exists_eq_diagonalMatrixUnits_pow` (theorem): consequently, a diagonal element of `GL_r(𝕜)`
  whose diagonal entries are within `ε` of `1` is the diagonal matrix of `d^e` for some
  `d : Fin r → 𝕜ˣ`.

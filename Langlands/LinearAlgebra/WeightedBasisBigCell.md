# The big cell for a basis with real weights

Module `Langlands.LinearAlgebra.WeightedBasisBigCell`, namespace
`Langlands.LinearAlgebra.WeightedBasis`.

Setting as in [WeightedBasisFiltration](WeightedBasisFiltration.md): a finite basis `b` of a
`K`-vector space `V` with real weights `w`. For an endomorphism `T` this module builds the
factorization `T = ℓ p` with `ℓ` lower unipotent (it does not raise weights and its
block-diagonal part is `1`) and `p` upper, by block Gaussian elimination, whenever certain
compressions of `T` are invertible. This is the "big cell" `U⁻ · P` of the general linear group
for the flag of the weight filtration. The construction is proved directly; nothing is taken
from the literature.

## Definitions

- `projGe b w c = proj b (fun i => c ≤ w i)`: the projection onto the vectors of weight `≥ c`.
- `compression b w T c = P T P + (1 - P)` with `P = projGe b w c`: the compression of `T` to the
  vectors of weight `≥ c`, extended by the identity.
- `bigCellUpper b w T = ∑ k, Ring.inverse (compression b w T (w k)) * coordEnd b k`: on `b k` it
  is the inverse of the compression at the weight `w k`.
- `bigCellLevi b w T = gr b w (Ring.inverse (bigCellUpper b w T))`.
- `bigCellDet b w T = ∏ k, det (compression b w T (w k))`.
- `IsWeightZero b w T`: `T (b j)` has weight `w j` for every `j`.

All of them are finite sums and products of `T`, fixed endomorphisms and `Ring.inverse`, which
makes their continuity in `T` immediate (used in `AdjointCentralizerConnected`).

## Results

Assume `hK : ∀ k, IsUnit (compression b w T (w k))` (equivalently `bigCellDet b w T ≠ 0`,
`forall_isUnit_compression_iff`).

- `compression_inverse_basis`: `v = (compression b w T (w k))⁻¹ (b k)` has weight `≥ w k`, and the
  weight-`≥ w k` part of `T v` is `b k`. Proof: with `P = projGe b w (w k)`,
  `(1 - P) * compression = 1 - P` and `P * compression = P T P`
  (`one_sub_projGe_mul_compression`, `projGe_mul_compression`), so `(1 - P) v = (1 - P) b k = 0`
  and `P T v = P T P v = P b k = b k`.
- `isUpper_bigCellUpper`: `bigCellUpper b w T` is upper (its columns are the vectors `v`).
- `mul_bigCellUpper_basis`, `isUpper_neg_mul_bigCellUpper`, `gr_mul_bigCellUpper`:
  `T * bigCellUpper b w T` sends `b k` to `b k` plus vectors of weight `< w k`, so it is upper
  for `-w` with block-diagonal part `1`.
- `isUnit_of_lowerUnipotent`: such an endomorphism has determinant `1` (`IsUpper.det_gr` for
  `-w` and `gr_neg`), hence is a unit; `isUnit_bigCellUpper`: if `T` is a unit, so is
  `bigCellUpper b w T = T⁻¹ (T * bigCellUpper b w T)`.
- `bigCell_factorization`: for a unit `T`,
  `T = (T * bigCellUpper b w T) * (bigCellUpper b w T)⁻¹`, where the second factor is an upper
  unit (`IsUpper.inv`).

For weight-preserving endomorphisms:

- `IsWeightZero.isUpper`, `IsWeightZero.isUpper_neg`, `IsWeightZero.gr_eq`,
  `IsWeightZero.mul_proj_comm` (they commute with every projection defined by a condition on the
  weights) and `IsWeightZero.inv`.
- `idempotent_mul_add_one_sub`: in a ring, if `P² = P`, `X P = P X` and `X Y = 1`, then
  `(P X + (1 - P)) (P Y + (1 - P)) = 1`.
- `IsWeightZero.bigCell`: a weight-preserving unit `T` lies in the big cell and
  `bigCellUpper b w T = T⁻¹`; its compressions are `P T + (1 - P)`, with inverse
  `P T⁻¹ + (1 - P)`. Hence `IsWeightZero.bigCellLevi`: `bigCellLevi b w T = T`.

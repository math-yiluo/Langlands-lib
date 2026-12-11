# The conjugate inverse transpose about the antidiagonal

Namespace `Langlands.GeneralLinear`. Let `R` be a commutative ring, `c` a ring automorphism of
`R`, and `J` the antidiagonal permutation matrix of size `n` (`weylLong n R`). Write `ī` for the
reversed coordinate `n - 1 - i`. The automorphism `X ↦ J c(X)⁻ᵀ J⁻¹` of `GL_n(R)` is the twist
whose fixed points form the unitary group of the antidiagonal Hermitian form; when `c` is the
conjugation of a quadratic extension this is the unitary condition at a fixed factor of the
similitude group (module `PrincipalSeriesInertBlock`, `fixedTwist_apply`).

## The twist

* `revTwist c : MulAut (GL (Fin n) R)`, defined as conjugation by `weylLong n R` composed with
  the inverse transpose and the coefficientwise action of `c`.
* `revTwist_entry`: `(revTwist c X)ᵢⱼ = c((X⁻¹)_{j̄ ī})`.
* `revTwist_revTwist`: if `c` is an involution, so is `revTwist c`.
* `revTwist_one_entry`: the identity matrix satisfies `c(1_{j̄ ī}) = 1ᵢⱼ`.

## Preserved subgroups and continuity

* `revTwist_mem_upperUnipotent`, `revTwist_mem_lowerUnipotent`: upper (lower) unipotent
  matrices go to upper (lower) unipotent matrices, since reversing both coordinates and
  transposing keeps the side of the diagonal.
* `revTwist_isDiag`: over a field, diagonal matrices stay diagonal.
* `revTwist_mem_integralMatrices`: over a valued field, if `c` preserves the valuation ring
  then matrices that are integral with integral inverse stay so.
* `continuous_revTwist`: over a topological ring, `revTwist c` is continuous when `c` is.

## Block embeddings

* `revTwist_blockEmbed`: if the coordinate embeddings `ι, ι' : Fin k ↪ Fin n` satisfy
  `ι'(ā) = (ι a)‾`, then `revTwist c (ι(Y)) = ι'(revTwist c Y)` for the block embeddings of
  `GL_k` (module `PrincipalSeriesBlockEmbedding`): the twist of a block at `ι` is the twisted
  block at the mirrored coordinates.
* `blockEmbed_mul_blockEmbed_apply`: for block embeddings at disjoint coordinates, the rows of
  `ι(Y) ι'(Z)` in the range of `ι` are those of `ι(Y)` and the other rows are those of `ι'(Z)`.
* `blockEmbed_commute`: block embeddings at disjoint coordinates commute.

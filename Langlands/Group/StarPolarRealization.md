# Star-closed polar realizations: complexification and block sums

Module `Langlands.Group.StarPolarRealization` (namespace `Langlands.Group.StarPolarCyclic`)
produces star-closed polar groups of complex matrices (`IsStarPolar`, module
`Langlands.Group.StarPolarIwasawa`) from matrix realizations over a real or complex field, and
from finite families of such realizations.

## Complexification

Let `k` be an `RCLike` field (`ℝ` or `ℂ`, possibly as a different type carrying such a
structure).

- `rclikeToComplex : k →+* ℂ`, `z ↦ re z + i · im z`, commutes with complex conjugation
  (`rclikeToComplex_star`) and is a closed embedding (`isClosedEmbedding_rclikeToComplex`, with
  the continuous left inverse `complexToRCLike`).
- Entrywise, it commutes with conjugate transpose (`conjTranspose_map_rclikeToComplex`) and maps
  unitary matrices to unitary matrices (`map_rclikeToComplex_mem_unitaryGroup`) and positive
  definite matrices to positive definite matrices (`posDef_map_rclikeToComplex`; a positive
  definite `A` is `b⋆ b` by `exists_eq_star_mul_self_of_posDef`, and the image is invertible).

For a group `X` and `f : X →* GL (Fin d) k`, `complexMatrixHom f : X →* Matrix (Fin d) (Fin d) ℂ`
is `x ↦ (f x).map rclikeToComplex`.

- `isEmbedding_complexMatrixHom`: if `f` is a closed embedding, `complexMatrixHom f` is a
  topological embedding (units embed openly into matrices, `Units.isOpenEmbedding_val`).
- `mem_range_of_mem_closure`: an invertible matrix in the closure of the matrices `f x` is some
  `f x`.
- **`isStarPolar_range_complexMatrixHom`**: if `f` is a closed embedding, its image is stable under
  conjugate transpose (`hstar : ∀ x, ∃ y, f y = star (f x)`), and every `x` has `a` with `f a`
  unitary and `f (x * a⁻¹)` positive definite (`hpolar`), then the range of `complexMatrixHom f`
  is a star-closed polar group.

## Block sums

For a finite type `V` and representations `φ v : X v →* Matrix (Fin (d v)) (Fin (d v)) ℂ`,
`blockHom φ` is the block-diagonal sum `x ↦ blockDiagonal' (fun v => φ v (x v))` on the product
group `∀ v, X v`, with values in matrices indexed by `Σ v, Fin (d v)`.

- `posDef_blockDiagonal'`, `isUnit_of_isUnit_blockDiagonal'`, `blockDiag'_mul_blockDiagonal'`:
  block-diagonal matrices are positive definite when their blocks are, and their invertibility
  passes to the blocks.
- **`isStarPolar_range_blockHom`**: if each range of `φ v` is a star-closed polar group, so is the
  range of `blockHom φ`. Closedness: block-diagonal matrices form a closed set, and the blocks of
  a limit lie in the closures of the ranges of the `φ v`; the polar property is checked blockwise.
- `isEmbedding_blockHom`: if each `φ v` is a topological embedding, so is `blockHom φ`.

## Provenance

This is derived content. Theorem 8.1 of A. W. Knapp, *Representation theory of semisimple
groups: an overview based on examples*, Princeton Mathematical Series 36 (1986), printed
pp. 205–207 (PDF pp. 219–221), registered `knapp-1986-representation-theory-semisimple-groups`,
is proved for linear connected reductive groups: its proof uses an Iwasawa decomposition
`G = K A N` (step (2)) and that matrix coefficients of finite-dimensional representations
separate points (step (3), "since `G` is linear"). This module produces matrix realizations
with the polar properties recorded in `IsStarPolar`, from a closed realization over `ℝ` or `ℂ`
that is stable under conjugate transpose. The block sum realizes a finite product of such groups,
such as `G(F_∞) = ∏_{v | ∞} G(F_v)` in `Langlands.Global.InfiniteAdelicStarPolarRealization`.

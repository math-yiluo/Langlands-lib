# The restriction-of-scalars embedding under extension of the coefficients

The module `Langlands.BaseChange.AlgebraRestrictionBaseChange` studies
`algebraRestrictionMatrixAlgHom` and `algebraRestrictionEmbedding` (module
`Langlands.BaseChange.CyclicInductionAlgebraMatching`), the embedding `M_m(E) → M_{md}(F)` defined
by an `F`-basis of a commutative `F`-algebra `E`. This extends the construction for a field
extension in Henniart–Herb (1995), §3.1, p. 139.

## Entries and injectivity

- `algebraRestrictionMatrixAlgHom_apply`: the entry of index
  `(finProdFinEquiv (i, k), finProdFinEquiv (j, k'))` of the image of `X` is the entry `(k, k')` of
  `Algebra.leftMulMatrix c (X i j)`, the matrix of multiplication by `X i j` in the basis `c`.
- `matrix_ext_finProdFin`: matrices indexed by `Fin (m * d)` are equal when their entries at the
  product indices are.
- `algebraRestrictionMatrixAlgHom_injective`: the embedding is injective, because
  `Algebra.leftMulMatrix` is (`Algebra.leftMulMatrix_injective`).

## Extension of the coefficients

Let `K` be a field, `L` a commutative `K`-algebra with a `K`-basis `b` indexed by `Fin d`, and
`A`, `B` commutative `K`-algebras. The basis `b.baseChange A` of `A ⊗[K] L` over `A` consists of
the vectors `1 ⊗ b k`.

- `baseChange_repr_map`, `leftMulMatrix_baseChange_map`: for a `K`-algebra map `ρ : A → B`, the
  coordinates and multiplication matrices in `b.baseChange B` of the image under
  `Algebra.TensorProduct.map ρ id` are the images under `ρ` of those in `b.baseChange A` (tensor
  induction and `Module.Basis.baseChange_repr_tmul`).
- `algebraRestrictionMatrixAlgHom_baseChange_map` and, on invertible matrices,
  `algebraRestrictionEmbedding_baseChange_map`: the embedding over `B` of the entrywise image of
  `X` under `ρ ⊗ id` is the entrywise image under `ρ` of the embedding over `A` of `X`. For a
  number field `K`, `L/K` finite and the projection of the adeles of `K` to a completion, this
  identifies the local components of the adelic embedding with the local embeddings.
- `leftMulMatrix_baseChange_includeRight`, `algebraRestrictionMatrixAlgHom_baseChange_includeRight`:
  on matrices over `L`, viewed in `A ⊗ L` through `y ↦ 1 ⊗ y`, the embedding over `A` is the
  embedding over `K` followed by `K → A`.

## Centralizers

In `mem_range_of_commute_restriction_baseChange`, the image `ι_b(x)` of an `m × m` matrix `x` over
`L` in `M_{md}(K)` has separable characteristic polynomial. Every matrix `Y` over `A` commuting
with the image of `ι_b(x)` in `M_{md}(A)` is the image under the embedding over `A` of
`∑_k c_k (x^k)'` for some `c : Fin (md) → A`, where `(x^k)'` is `x^k` read in `A ⊗ L`. The proof
writes `Y` as a combination of the powers of `ι_b(x)` (`exists_eq_sum_pow_of_commute_map`) and uses
that the embedding is an `A`-algebra map compatible with `L → A ⊗ L`. Taking `A = K` or
`A = 𝔸_K` specializes this matrix result to rational or adelic coefficients.

Henniart–Herb identify the common local centralizer in §3.4, p. 140, and §7.5, p. 166. They
use the rational and adelic centralizers in the comparison in §7.7, p. 168. The field
containment argument is in §7.3, p. 165.

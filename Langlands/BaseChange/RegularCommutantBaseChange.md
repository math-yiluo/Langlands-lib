# Commutants of regular semisimple matrices after extension of scalars

The module `Langlands.BaseChange.RegularCommutantBaseChange` describes the matrices commuting
with a matrix with separable characteristic polynomial, over the base field and over every
commutative algebra.

Let `F` be a field and `A` an `n × n` matrix over `F` with separable characteristic polynomial.

- `exists_eq_sum_pow_of_commute`: every matrix `B` over `F` commuting with `A` is
  `∑_{k < n} c_k A^k` for some `c : Fin n → F`. By `regularMatrixCentralizerAlgebra`, `B` is a
  polynomial `p(A)`; by the Cayley–Hamilton theorem (`Matrix.aeval_self_charpoly`), `p(A)` equals
  `(p mod χ_A)(A)`, and `p mod χ_A` has degree `< n` (`natDegree_modByMonic_lt`). The case `n = 0`
  is trivial.
- `exists_eq_sum_pow_of_commute_map`: let `R` be a commutative `F`-algebra and `Y` an `n × n`
  matrix over `R` commuting with the image `A'` of `A` in `M_n(R)`. Then
  `Y = ∑_{k < n} c_k (A^k)'` for some `c : Fin n → R`.

## Proof of the extension

For an `F`-linear endomorphism `T` of `M_n(F)`, `matrixExtend T` is its `R`-linear extension to
`M_n(R)`: `Y ↦ ∑_{i,j} Y_{ij} (T E_{ij})'`, where `E_{ij}` are the matrix units
(`Matrix.single i j 1`). The lemmas `matrixExtend_map`, `matrixExtend_comp`, `matrixExtend_id` and
`matrixExtend_sub` show that it agrees with `T` on matrices over `F` and respects composition,
the identity and differences. `matrixExtend_commutator` computes the extension of
`Φ : X ↦ X A - A X` as `Y ↦ Y A' - A' Y`, and `matrixExtend_linearCombination` the extension of
`V ∘ P`, where `V : F^n → M_n(F)`, `c ↦ ∑ c_k A^k`, and `P : M_n(F) → F^n` is linear.

Over `F`, the kernel of `Φ` lies in the range of `V` by the first statement. Linear algebra over a
field gives `P` with `V (P X) = X` on the range of `V` (a right inverse of `V` onto its range,
extended by `LinearMap.exists_extend`), so `Ψ = id - V ∘ P` vanishes on the kernel of `Φ`. Hence
`Ψ = Λ ∘ Φ` for some linear `Λ` (a right inverse of `Φ` onto its range composed with `Ψ`, extended
to `M_n(F)`). Extending to `R`, `matrixExtend Ψ = matrixExtend Λ ∘ matrixExtend Φ`; for `Y`
commuting with `A'` the right side vanishes, and `matrixExtend Ψ Y = 0` says
`Y = ∑_k c_k (A^k)'` with `c_k = ∑_{i,j} Y_{ij} (P E_{ij})_k`.

The second statement is the flat base change of the commutant: the commutant of `A` is the
kernel of an `F`-linear map, and its formation commutes with `R ⊗_F -`. It is used for the
centralizer of a regular semisimple rational matrix in a group of adelic matrices.

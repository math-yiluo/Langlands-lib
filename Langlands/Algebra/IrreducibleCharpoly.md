# Matrices with irreducible characteristic polynomial

The module `Langlands.Algebra.IrreducibleCharpoly` (namespace `Langlands.IrreducibleCharpoly`)
proves elementary linear-algebra facts about irreducible characteristic polynomials of
`n × n` matrices over a field `k`. If `M.charpoly` is irreducible, then `M` makes `k^n` a simple
`k[X]`-module: it has no nonzero proper invariant subspace. Consequently, a nonzero matrix `G`
with `M G = G D` is invertible. A block upper triangular matrix with at least two diagonal
blocks has a reducible characteristic polynomial.

## Results

- `aeval_mul_eq_mul_aeval`: if `M * G = G * D`, then `p(M) * G = G * p(D)` for every polynomial
  `p`.
- `eq_zero_of_aeval_mulVec_eq_zero`: if `M.charpoly` is irreducible, `p ≠ 0` and
  `deg p < n`, then `p(M) v = 0` implies `v = 0`.
- `det_ne_zero_of_mul_eq_mul`: if `M.charpoly` is irreducible, `M * G = G * D` and `G ≠ 0`, then
  `G.det ≠ 0`. Acting on column vectors, `G` intertwines the action of `D` with the action of
  `M` (`G (D w) = M (G w)`). So a nonzero intertwiner into the space acted on by a matrix with
  irreducible characteristic polynomial is invertible.
- `not_irreducible_prod`: a product over a finset of monic polynomials of positive degree with
  at least two distinct indices is not irreducible.
- `not_irreducible_charpoly_of_blockUpper`: let `B : GeneralLinear.BlockShape n` have at least
  two blocks (module `Langlands.Group.GL.Blocks`). If `M (B.index i a) (B.index j b) = 0`
  whenever block `j` precedes block `i`, then `M.charpoly` is not irreducible.

## Proofs

For `eq_zero_of_aeval_mulVec_eq_zero`: `M.charpoly` has degree `n`, so it does not divide `p`.
Since it is irreducible, it is coprime to `p`, and a Bézout identity `a χ + b p = 1` combined
with Cayley–Hamilton (`Matrix.aeval_self_charpoly`) gives `b(M) p(M) = 1`.

For `det_ne_zero_of_mul_eq_mul`, choose `x₀` with `v = G x₀ ≠ 0`. The linear map
`c ↦ p_c(M) v` from `k^n` to `k^n` is injective by the previous result, where `p_c` is the
polynomial of degree below `n` with coefficient vector `c` (Mathlib's `degreeLTEquiv`). An
injective endomorphism of `k^n` is surjective. Every value `p_c(M) v` equals
`G (p_c(D) x₀)` by `aeval_mul_eq_mul_aeval`, so `G` is surjective, hence a unit, and
`G.det ≠ 0`.

For `not_irreducible_charpoly_of_blockUpper`, the hypothesis says that `M` is block triangular
for the map sending a coordinate to its block (Mathlib's `Matrix.BlockTriangular`). Then
`Matrix.BlockTriangular.charpoly` writes `M.charpoly` as the product of the characteristic
polynomials of the diagonal blocks. These are monic of positive degree, and the first two
blocks are distinct, so `not_irreducible_prod` applies.

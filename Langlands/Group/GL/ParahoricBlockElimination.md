# Block elimination over a local ring

The module `Langlands.Group.GL.ParahoricBlockElimination` (namespace
`Langlands.GeneralLinear`) proves the matrix identity
behind the Iwahori factorization of a parahoric subgroup of `GL_n` over the ring of integers
of a nonarchimedean local field: a parahoric subgroup is the product, in either order, of its
intersections with a lower unipotent radical, the Levi and the upper unipotent radical.

## Statement

`exists_blockLDU_of_isUnit_det`. Let `R` be a commutative local ring with maximal ideal `𝔪`,
`ι` a finite type with decidable equality, `α` a linear order and `b : ι → α` a labelling.
The fibres of `b` are the blocks, ordered by `α`. Let `M : Matrix ι ι R` have unit
determinant and satisfy `M x y ∈ 𝔪` whenever `b y < b x`, so that `M` is block upper
triangular modulo `𝔪`. Then `M = L * D * U`, where

- `L` is lower block unitriangular: `L x y = 0` if `b x < b y`, `L x y = 1 x y` if
  `b x = b y`, and `L x y ∈ 𝔪` if `b y < b x`;
- `D` is block diagonal: `D x y = 0` if `b x ≠ b y`;
- `U` is upper block unitriangular: `U x y = 0` if `b y < b x`, `U x y = 1 x y` if
  `b x = b y`.

The statement begins with `∀ N`, `Fintype.card ι = N` and quantifies over `ι` in a fixed
universe. This is the form in which the strong induction on `N` is carried out. To apply it,
take `N = Fintype.card ι`.

## Proof

The proof uses strong induction on the number `N` of indices. An empty index type gives
`L = D = U = 1`. Otherwise choose `x₀` with `b x₀` minimal and split `ι` as the first block
`{x | b x = b x₀}` together with its complement, using `Equiv.sumCompl`. In these
coordinates `M = [[A, B], [C, D₁]]`, and every entry of `C` lies in `𝔪`.

1. Modulo `𝔪`, `M` is block upper triangular, so `det M ≡ det A · det D₁`. Since `det M`
   is a unit, `det A` is a unit in the residue field, hence in `R`.
2. With `A` invertible, the Schur complement `S = D₁ - C A⁻¹ B` has unit determinant
   (`det_fromBlocks₁₁`). Its entries below its diagonal blocks lie in `𝔪`: those of `D₁`
   do by hypothesis, and `C A⁻¹ B` has all entries in `𝔪`.
3. The induction hypothesis on the complement, which has fewer indices, gives
   `S = L₂ D₂ U₂`. The block identity
   `[[A, B], [C, D₁]] = [[1, 0], [C A⁻¹, L₂]] · [[A, 0], [0, D₂]] · [[1, A⁻¹ B], [0, U₂]]`
   is then verified by block multiplication.
4. Transporting the three factors back along the splitting equivalence gives `L`, `D` and
   `U`. The entry conditions are checked block by block. In particular, the entries of
   `C A⁻¹` lie in `𝔪`.

# Smooth compact Iwasawa factors and the block decomposition `G = P K`

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.LeviIwasawa`,
namespace `Langlands.NormalizedIntertwining.Archimedean.LeviTensor`.

Let `F = ℝ` or `ℂ` (any `RCLike F`), `G = GL_n(F)` and `K = unitaryCompact F n` (`O(n)` or
`U(n)`). Every `x ∈ G` factors as `x = b k` with `b` upper triangular and `k ∈ K` (Iwasawa
decomposition), and the factor `k` can be chosen to depend smoothly on `x`. For a block shape
`B` of `n`, with standard parabolic `P = B.parabolic F` and Levi `M = B.Levi F`, this gives
`G = P K`. This file records these facts in the form used to build smooth functions on `G`
from data on `P` and `K`. It is internal infrastructure: the decomposition `G = P K` and the
identity `P ∩ K = K_M` are standard (Moeglin–Waldspurger 1989 use them throughout
Chapter I), and the smooth factors come from the Library.

## Definitions

- `CompactFactor F n` is a smooth compact Iwasawa factor: a map `κ` on `n × n` matrices whose
  entries are smooth on the invertible matrices, with `κ(x)` in the unitary group and
  `x κ(x)^*` upper triangular for every `x ∈ GL_n(F)`.
- `realCompactFactor n : CompactFactor ℝ n` is the Library's signed orthogonal part
  `PrincipalSeriesExtension.signedOrthogonal`, with entries
  `gramColumn i j x · (√G_i(x))⁻¹ (√G_{i+1}(x))⁻¹` (Gram determinants `G_l`).
- `complexCompactFactor n : CompactFactor ℂ n` is the Library's unitary Iwasawa factor
  `ComplexPrincipalSeriesExtension.phaseOrth`.
- For `κ : CompactFactor F n`:
  - `κ.part x` is `κ(x)` as an element of `K ⊆ GL_n(F)`;
  - `κ.parabolicPart B x` is `p(x) = x κ(x)⁻¹`, an element of `P` (being upper triangular);
  - `κ.leviPart B x` is the Levi part `m(x)` of `p(x)` (`B.leviProjection F`);
  - `κ.leviMatrix B X i` is the diagonal block `i` of the matrix `X κ(X)^*`, defined for all
    matrices `X`.

## Statements

Smoothness on matrices (general lemmas):

- `contDiffOn_matrix_of_entries`: a matrix-valued map is smooth on a set when its entries are.
- `contDiff_matrixEntry`, `contDiff_star_field`: entries and `z ↦ z̄` are smooth (over `ℝ`).
- `contMDiff_mul_fun`, `contMDiff_const_mul_fun`: products and constant multiples of smooth
  complex functions on `GL_n(F)` are smooth.
- `isUpperTriangular_mul_star_diagonal_mul`: if `x = b κ` with `b` upper triangular and
  `κ κ^* = 1`, then `x (D κ)^*` is upper triangular for every diagonal matrix `D`.
- `inv_val_eq_star`: for `a ∈ K`, `a⁻¹ = a^*` as matrices.

The decomposition, for `κ : CompactFactor F n`:

- `part_val`, `part_mem` (`κ(x) ∈ K`), `upper_part` (`x κ(x)⁻¹` is upper triangular).
- `parabolicPart_mul_part`: `x = p(x) κ(x)`.
- `exists_leviCompact_of_eq_mul` (comparison of decompositions): if `x = p k` with `p ∈ P` and
  `k ∈ K`, there is `q ∈ K_M = ∏ i, K_i` (`leviCompact F B`) with `κ(x) = q k` (`q` embedded
  block diagonally) and `m(x) = m_p q⁻¹`, where `m_p` is the Levi part of `p`.

Smoothness of the factors:

- `leviMatrix_val`: at `x ∈ GL_n(F)`, `κ.leviMatrix B x i` is the block `i` of `m(x)`.
- `contDiffOn_leviMatrix` and `contDiffOn_unitsExtension_leviMatrix`: `X ↦ κ.leviMatrix B X i`,
  and its composite with the extension by zero of a smooth function on `GL_{N_i}(F)`, are smooth
  on the invertible matrices.
- `contMDiff_comp_mul_part`: for smooth `h` on `GL_n(F)` and `y ∈ GL_n(F)`, the function
  `x ↦ h(y κ(x))` is smooth.
- `contMDiff_comp_leviPart`: for smooth `w` on `GL_{N_i}(F)`, `x ↦ w(m(x)_i)` is smooth.
- `contMDiff_comp_leviPart_of_mem`: for subspaces `U_i` of smooth functions and `φ` in the
  span `leviSpan U` of products (module `LeviTensor`), `x ↦ φ(m(x))` is smooth.

## Proofs

Smoothness of a matrix-valued map is checked entrywise through the linear equivalence of
matrices with arrays (`Matrix.ofLinearEquiv`). For `realCompactFactor`, the Gram determinants
are smooth and positive at invertible matrices (`contDiff_gram`, `gram_pos`), so their square
roots and inverses are smooth there; for `complexCompactFactor`, the entry `(i, j)` of
`phaseOrth y` is the Gram expression of exponent `0` and polynomial `X_{(i,j)}`, smooth by
`contDiffOn_gramExpression`. Upper triangularity: write `x = diag(a) u k` (the Library's
`exists_diagonalUnits_mul_upperUnipotent_mul_unitaryCompact`); then the Library's
`signedOrthogonal_mul`, resp. `phaseOrth_mul`, gives `κ(x) = D k` with `D` diagonal, and
`x κ(x)^* = (diag(a) u) D^*` is upper triangular. An upper triangular invertible matrix lies in
every standard parabolic (`BlockShape.mem_parabolic_of_isUpperTriangular`).

For the comparison, `c = κ(x) k⁻¹ = p(x)⁻¹ p` lies in `P ∩ K`; the Library's
`compactLeviEmbedding_projection` shows that `c` is the block diagonal embedding of its Levi
projection `q`, whose blocks are in the `K_i`. Then `p(x) = p c⁻¹`, and the Levi projection is
a homomorphism.

The smoothness statements apply the Library's `contMDiff_of_contDiffOn`: a function on
`GL_n(F)` is smooth when it is the restriction of a function smooth on the open set of invertible
matrices. Here these are `X ↦ h̃(y κ(X))` and `X ↦ ∏_i w̃_i(κ.leviMatrix B X i)`, where `h̃`,
`w̃_i` are the extensions by zero (`unitsExtension`), smooth on the invertible matrices by
`contDiffOn_unitsExtension`. The span case follows from the product case by
`leviSpan_induction`, smoothness being stable under sums and scalar multiples.

# Principal series along the block Levi

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.LeviPrincipalSeries`,
namespace `Langlands.NormalizedIntertwining.Archimedean.LeviTensor`.

Let `F = ℝ` or `ℂ` (any `RCLike F`), `G = GL_N(F)`, `B` a block shape of `N` with standard
parabolic `P = M U_P`, Levi `M = ∏_i GL_{n_i}(F)` (`B.Levi F`) and inducing character
`χ_s(m) = ∏_i |det m_i|_F^{s_i} · δ_P(m)^{1/2}` (`inducingCharacter B s`, with
`|x|_F = ‖x‖^{[F:ℝ]}`; the modulus factor is `∏_i |det m_i|_F^{blockHalfExponent B.size i}`). The
slice of a function `f` on `G` at `g` is the function `m ↦ χ_s(m)⁻¹ f(m g)` on `M` (the
Library's `slice B s f g`).

Principal series induce in stages: inducing a character of the diagonal torus to `G` is the
same as inducing it first to `M` and then from `P` to `G`. This file proves the function-level
form of this statement that the comparison of block induction with standard modules needs, as
a covariance law: for a function `f` in the principal series of `χ`, every slice of `f`
transforms under the upper triangular Borel subgroup of `M` by the product of the block
principal-series characters (`slice_leviBorel`); conversely, a smooth function that is left
invariant under `U_P` and whose slices obey this law lies in the principal series of `χ`
(`mem_principalSeries_of_slice`). This does not say that a slice is a finite sum of products of
functions of the blocks: an arbitrary smooth slice need not be one. Finite sums of block
products arise only under `K`-finiteness, from the block restrictions of the `K`-translates
(`slice_mem_leviSpan_of_blockRestriction`, module `LeviRestriction`). The relation between the
characters is

  `χ_{(i, a)}(x) = χb_{i, a}(x) · |x|_F^{s_i}`  (hypothesis `hχ`),

where `(i, a)` is position `a` of block `i` (`B.indexEquiv ⟨i, a⟩`). The modulus characters
match because `δ_B^{1/2} = δ_P^{1/2} · δ_{B_M}^{1/2}`, which in the Library's conventions is
the identity `blockHalfExponent_eq_rank`. This is the standard transitivity of induction
(Moeglin–Waldspurger 1989, Chapter I, use it implicitly); the file is internal
infrastructure. Finally the file provides the transfer data (module `LeviTransfer`) whose source
is `I(δ, s)_K`, the `K`-finite part of the induced representation `I(δ, s)`.

## Definitions

- `globalDiagonal e : Fin N → Fˣ`, for blockwise diagonal entries
  `e : ∀ j, Fin (B.size j) → Fˣ`, is the diagonal of `G` with entry `e j b` at position
  `B.indexEquiv ⟨j, b⟩`.
- `inducedTransferData s δ hV L hL htr hder : TransferData F B s V` is the transfer data with
  source space `S = I(δ, s)_K` (`inducedKFinite δ s`), block spaces `U_i = (δ_i)_K`
  (`(δ i).KFinite`) and blockwise linear maps `L_i` into target spaces `V_i`. The hypotheses
  are: the functions of `V_i` are smooth (`hV`); `L_i` maps `(δ_i)_K` into `V_i` (`hL`) and
  commutes there with right translation by `K_i = unitaryCompact F n_i` (`htr`) and with right
  derivatives (`hder`).

## Statements

Block coordinates and the Borel subgroup of the Levi:

- `val_indexEquiv`: position `a` of block `i` is `start i + a`.
- `indexEquiv_lt_iff`: positions within one block are ordered as in the block.
- `leviEmbedding_mem_upperUnipotent`: a blockwise upper unipotent element of `M` is upper
  unipotent in `G`.
- `leviEmbedding_borel`: the blockwise product `(diag(e_j) u_j)_j` embeds as
  `diag(globalDiagonal e) · u`.
- `globalDiagonal_indexEquiv`: `globalDiagonal e` at position `(j, b)` is `e j b`.
- `leviEmbedding_mem_unitaryCompact_of_mem`: `K_M = leviCompact F B` embeds into `K`.

Determinant characters:

- `ofReal_prod_cpow`: `(∏ x_i)^z = ∏ x_i^z` for nonnegative reals `x_i`.
- `detCharacter_diagonalUnits`: `|det diag(e)|_F^z = ∏_a (|e_a|_F)^z`.
- `det_eq_one_of_mem_upperUnipotent`, `detCharacter_eq_one_of_det`,
  `inducingCharacter_eq_one_of_upperUnipotent`: upper unipotent elements have determinant `1`,
  so `χ_s` is trivial on blockwise upper unipotent elements.

Normalization in stages and slices:

- `principalSeriesCharacter_globalDiagonal` (under `hχ`): the principal-series character of
  `χ` (including the modulus factor `δ_B^{1/2}`) at `globalDiagonal e` equals
  `χ_s((diag e_j)_j) · ∏_j χb_j(e_j)`, where `χb_j(e_j)` is the block principal-series
  character (including `δ_{B_j}^{1/2}`).
- `apply_leviBorel_mul`: for `f ∈ PS(χ)`, left translation by the embedded
  `(diag(e_j) u_j)_j` multiplies `f` by the principal-series character at `globalDiagonal e`.
- `slice_leviBorel` (under `hχ`): for `f ∈ PS(χ)` and every `g`, the slice at `g` satisfies
  `slice((diag(e_j) u_j)_j · x) = (∏_j χb_j(e_j)) · slice(x)` for blockwise upper unipotent
  `u` and all `x ∈ M`.
- `mem_principalSeries_of_slice` (under `hχ`), the converse: a smooth function `f`, left
  invariant under `U_P` (`B.unipotentSubgroup F`), whose slices satisfy
  `slice_g((diag(e_j) u_j)_j) = (∏_j χb_j(e_j)) · slice_g(1)` for all `g`, `e` and blockwise
  upper unipotent `u`, lies in `PS(χ)`.

`K`-finiteness:

- `finiteDimensional_slice_translates`: if the right `K`-translates of `h` span a
  finite-dimensional space, so do the right `K_M`-translates of the slice of `h` at `1`.

## Proof notes

- `principalSeriesCharacter_globalDiagonal` reindexes the product over positions of `G` by
  `B.indexEquiv` as a product over blocks and positions in blocks (`Fintype.prod_sigma`), then
  compares exponents factor by factor: `|x|^{s_i}` from `hχ`, the determinant factor of
  `χ_s`, and the half exponents, which agree by `blockHalfExponent_eq_rank` and
  `B.sum_eq`.
- `mem_principalSeries_of_slice`: for `a` diagonal and `w` upper unipotent, `diag(a) w` lies
  in `P`, so it equals `v · m` with `v ∈ U_P` and `m` its Levi part
  (`eq_unipotent_mul_leviEmbedding`). The blocks of `m` are `diag(e_j) u_j` with `e_j` the
  block of `a` and `u_j` the diagonal block of `w`, which is upper unipotent (computed entry
  by entry in `hentry`). Then `f(diag(a) w g) = f(m g) = χ_s(m) slice_g(m)`, and the
  hypothesis together with `principalSeriesCharacter_globalDiagonal` gives the transformation
  law of `PS(χ)`.
- `finiteDimensional_slice_translates`: the `K_M`-translate of the slice at `1` by `q` is the
  slice at `1` of the right `K`-translate by the embedded `q` (`χ_s` is trivial on `K_M`), so
  the span lies in the image of the finite-dimensional span of `K`-translates under the
  linear map `sliceLinear s 1`.
- The fields of `inducedTransferData` come from the Library's stability of `I(δ, s)` under
  right translation and right derivatives (`rightTranslation_mem_inducedSpace`,
  `rightDerivative_mem_inducedSpace`, `rightDerivative_mem_kFiniteVectors`), the definition of
  `inducedSpace` (left `U_P`-invariance and slices in the Levi product), and
  `mem_leviSpan_kFinite` from module `LeviTensor` for the slices of `K`-finite functions.

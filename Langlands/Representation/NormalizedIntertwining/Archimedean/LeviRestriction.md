# Restriction of principal-series functions to the blocks of the Levi

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.LeviRestriction`,
namespace `Langlands.NormalizedIntertwining.Archimedean.LeviTensor`.

Let `F = ℝ` or `ℂ` (any `RCLike F`), `G = GL_N(F)`, `B` a block shape of `N` with Levi
`M = ∏_i GL_{n_i}(F)` (`B.Levi F`), `K = unitaryCompact F N`, `K_i = unitaryCompact F n_i` and
`K_M = leviCompact F B`. The inducing character is
`χ_s(m) = ∏_i |det m_i|_F^{s_i} · δ_P(m)^{1/2}` (`inducingCharacter B s`), and the slice of
`f` at `g` is `m ↦ χ_s(m)⁻¹ f(m g)` (`slice B s f g`).

The file restricts a function on `G` to one block of `M`: with `ι_i t ∈ M` the element with
`t` in block `i` and `1` in the other blocks, the restriction of `f` to block `i` is

  `t ↦ slice_1 f (ι_i t) = |det t|_F^{-(s_i + h_i)} f(ι_i t)`,

where `h_i = blockHalfExponent B.size i` is the exponent of `δ_P^{1/2}` on block `i`. The main
result is a converse to "slices of principal-series functions are tensor products": for a
`K`-finite function `h` in the principal series of a character `χ` related to block
characters `χb_i` by

  `χ_{(i, a)}(x) = χb_{i, a}(x) · |x|_F^{s_i}`  (hypothesis `hχ`, with `χb_{i, a}(1) = 1`),

the block restrictions of `h` lie in the block principal series, and if the block restrictions
of all `K`-translates of `h` lie in spaces `U_i`, then the slice of `h` at `1` lies in the span
of products of functions of the `U_i` (`leviSpan U`, module `LeviTensor`). This gives transfer
data (module `LeviTransfer`) whose source is a space of `K`-finite principal-series functions.
This is transitivity of induction in the form needed to compare standard modules with block
induction (Moeglin–Waldspurger 1989, Chapter I, use it implicitly); the file is internal
infrastructure.

## Definitions

- `blockSingle i t : B.Levi F` is `ι_i t`, the element with `t` in block `i` and `1` in the
  other blocks (`Pi.mulSingle`).
- `blockInclusionMatrix i X` is the `N × N` matrix with the matrix `X` in the diagonal block
  `i`, the identity in the other diagonal blocks and `0` off the diagonal blocks (reindexed by
  `B.indexEquiv`).
- `blockRestriction s i : (GL_N(F) → ℂ) →ₗ[ℂ] (GL_{n_i}(F) → ℂ)` is the linear map
  `f ↦ (t ↦ slice B s f 1 (blockSingle i t))`.
- `restrictionTransferData s hχ hχb S hS hfin htr hder U hU hsmU hV L hL htrL hderL :
  TransferData F B s V` is the transfer data with source `S`, block spaces `U_i` and blockwise
  linear maps `L_i` into target spaces `V_i`. The hypotheses: `hχ` and `hχb` as above; the
  functions of `S` lie in `PS(χ)` (`hS`), have finite-dimensional spans of right `K`-translates
  (`hfin`), and `S` is stable under right translation by `K` (`htr`) and right derivatives
  (`hder`); the block restrictions of the functions of `S` lie in `U_i` (`hU`); the functions
  of `U_i` and of `V_i` are smooth (`hsmU`, `hV`); `L_i` maps `U_i` into `V_i` (`hL`) and
  commutes there with right translation by `K_i` (`htrL`) and right derivatives (`hderL`).

## Statements

The block inclusion:

- `blockSingle_same`, `blockSingle_ne`, `blockSingle_mul`: block `i` of `ι_i t` is `t`, the
  other blocks are `1`, and `ι_i` is multiplicative.
- `blockSingle_mem_leviCompact`: `ι_i` maps `K_i` into `K_M`.
- `detCharacter_neg`: `|det g|_F^{-z} = (|det g|_F^z)⁻¹`.
- `inducingCharacter_blockSingle`: `χ_s(ι_i t) = |det t|_F^{s_i + h_i}`.
- `blockInclusionMatrix_val`: for invertible `t`, `blockInclusionMatrix i t` is the matrix of
  the embedding of `ι_i t` in `G`.
- `contDiff_blockInclusionMatrix`: `blockInclusionMatrix i` is smooth.
- `contMDiff_comp_blockSingle`: for smooth `f` on `G`, `t ↦ f(ι_i t)` is smooth.

Block restriction:

- `blockRestriction_apply`: the defining formula.
- `blockRestriction_eq`: `blockRestriction s i f t = |det t|_F^{-(s_i + h_i)} · f(ι_i t)`.
- `contMDiff_blockRestriction`: the restriction of a smooth function is smooth.
- `rightTranslation_blockRestriction`: for `k ∈ K_i`, right translation by `k` of the
  restriction is the restriction of the right translate by `ι_i k`.
- `finiteDimensional_blockRestriction_translates`: if the right `K`-translates of `h` span a
  finite-dimensional space, so do the right `K_i`-translates of its restriction to block `i`.

Restrictions of principal-series functions:

- `principalSeriesCharacter_one'`: the principal-series character of characters `c_a` with
  `c_a(1) = 1` is `1` at the identity diagonal.
- `positionCharacter_one` (under `hχ`, `hχb`): `χ_p(1) = 1` for every position `p`.
- `apply_upperUnipotent_mul`: if `χ_p(1) = 1` for all `p`, functions of `PS(χ)` are left
  invariant under upper unipotent matrices.
- `blockRestriction_mem_principalSeries` (under `hχ`, `hχb`): for `f ∈ PS(χ)` and every block
  `i`, the restriction of `f` to block `i` lies in `PS(χb_i)` (`principalSeries F n_i (χb i)`).

Slices from block restrictions:

- `exists_update_eq`: for `m ∈ M` and a block `i` there are diagonal entries `e`, blockwise
  upper unipotent `u` and `k ∈ K_M` such that for every `t`, replacing block `i` of `m` by `t`
  gives `(diag(e_j) u_j)_j · (ι_i t · k)`.
- `slice_update_eq` (under `hχ`): for such a factorization and `f ∈ PS(χ)`, the function
  `t ↦ slice_1 f (m with block i replaced by t)` equals `(∏_j χb_j(e_j))` times the restriction
  to block `i` of the right translate of `f` by `k`; here `χb_j(e_j)` is the block
  principal-series character.
- `slice_mem_leviSpan_of_blockRestriction` (under `hχ`): if `h ∈ PS(χ)`, the right
  `K`-translates of `h` span a finite-dimensional space, and the restriction to block `i` of
  every right `K`-translate of `h` lies in `U_i` for every `i`, then
  `slice B s h 1 ∈ leviSpan U`.

## Proof notes

- `contMDiff_comp_blockSingle` extends `f` to all matrices (`unitsExtension`), which is smooth
  on the invertible matrices, and composes with the smooth map `blockInclusionMatrix i`,
  whose entries are constants or entries of `X` (`contDiffOn_matrix_of_entries`).
- `blockRestriction_mem_principalSeries` applies `slice_leviBorel` (module
  `LeviPrincipalSeries`) at `g = 1` to the blockwise Borel element that is `diag(a) u` in block
  `i` and `1` elsewhere; the product of block characters reduces to `χb_i(a)` since the other
  factors are characters at the identity diagonal.
- `slice_mem_leviSpan_of_blockRestriction` uses `mem_leviSpan_of_partial` (module
  `LeviTensor`) with the finite-dimensional spaces `A_i` = image of the span of right
  `K`-translates of `h` under the restriction to block `i`, which lie in `U_i`. Its hypothesis
  asks that every partial function `t ↦ slice_1 h (m with block i replaced by t)` lie in `A_i`;
  this follows from `exists_update_eq`, which comes from the Iwasawa decomposition
  `GL_n = (diagonal)(upper unipotent) K_n` in each block other than `i`
  (`PrincipalSeries.exists_diagonalUnits_mul_upperUnipotent_mul_unitaryCompact`), and
  `slice_update_eq`.
- In `restrictionTransferData`, left `U_P`-invariance comes from `apply_upperUnipotent_mul`
  because `U_P` is upper unipotent (`BlockShape.unipotentSubgroup_le_upperUnipotent`), and the
  slice condition from `slice_mem_leviSpan_of_blockRestriction`, using that `S` is stable under
  `K`.

# Induction in stages for archimedean block induction: the induced map

This file, in the namespace `Langlands.NormalizedIntertwining.Archimedean.Stages`, defines the
map that induces a linear map on functions on a block Levi subgroup to functions on
`GL_N(F)`, `F = ℝ` or `ℂ` (any `RCLike` field), from the upper block parabolic subgroup, and
proves its basic properties: the formula for every parabolic-times-unitary factorization,
equivariance under the unitary group, and its behaviour along a refinement of the block shape.

## Setting

`C : BlockShape N` is a block shape with block sizes `n_1, …, n_c`, `P_C = M_C U_C` the upper
block parabolic of `GL_N(F)` with block-diagonal Levi `M_C = ∏_i GL_{n_i}(F)`, and `K = U(N)`
(`unitaryCompact F N`). For a parameter `z ∈ ℂ^c` the Library's normalized inducing character
is `χ_{C,z}(m) = ∏_i |det m_i|^{z_i + ρ_i}` (`inducingCharacter`, with the half exponents
`ρ_i = blockHalfExponent C.size i`), and the slice of a function `f` on `GL_N(F)` at `g` is
`slice C z f g : m ↦ χ_{C,z}(m)⁻¹ f(ι(m) g)` on `M_C` (`ι = C.leviEmbedding F`).

## Characters

- `normalizedDeterminantAbs_of_mem`: a unitary matrix has `|det| = 1`.
- `determinant_parabolic`: the determinant of an element of `P_C` is the product of the
  determinants of its diagonal blocks; hence `determinant_of_mem_unipotent`: elements of the
  unipotent radical `U_C` have determinant `1`.
- `inducingCharacter_mul`: `χ_{C,z}` is multiplicative on `M_C`.
- `inducingCharacter_eq_one`, `inducingCharacter_of_compact`, `inducingCharacter_of_unipotent`:
  `χ_{C,z}(k) = 1` when every block of `k` has `|det| = 1`, in particular when every block is
  unitary, or when every block `k_i` lies in the unipotent radical of a block shape `D_i` of
  `n_i`.

## Slices

`sliceMap C z g` is the slice at `g` as a `ℂ`-linear map `f ↦ slice C z f g`.
`slice_leviEmbedding_mul`: for `k ∈ M_C` with unitary blocks,
`slice C z f (ι(k) g) = m ↦ slice C z f g (m k)` (the character is trivial on `k`).
`slice_mul_right`: `slice C z f (g k) = slice C z (f ∘ R_k) g`, `R_k` right translation by `k`.

## The induced map

Every `g ∈ GL_N(F)` factors as `g = q κ` with `q ∈ P_C` and `κ ∈ K` (the Library's
`exists_parabolic_mul_unitary`, from the Gram–Schmidt factorization); `iwasawaParabolic C g`
and `iwasawaCompact C g` are a chosen such factorization (`iwasawa_eq`). For a linear map `L`
on the functions on `M_C`,

`stageMap C z L f (g) = χ_{C,z}(m_q) · L(slice C z f κ)(m_q)`,  with `g = q κ` chosen,

where `m_q = C.leviProjection F q` is the Levi component of `q`. It is linear in `f`. When
`L = ⊗_i T_i` is the tensor product of linear maps `T_i` on functions on `GL_{n_i}(F)` (the
file `StageTensor.lean`), `stageMap C z L f` is the function obtained by applying `⊗_i T_i` to
the restriction of `f` to `M_C κ` and inducing back. Mathematically this is the induced
intertwining map `Ind_{P_C}^{G}(⊗_i T_i)` in the normalized realization used by the Library
(functions transforming on the left under `P_C` by `χ_{C,z}`); that identification is context
for the later use of the map and is not stated here.

The choice of factorization does not matter for the functions considered:

- `IsSliceEquivariant C z L f` states that for every unitary `κ` and every `k ∈ M_C` with
  unitary blocks, `L` commutes with right translation by `k` on the slice of `f` at `κ`:
  `L(m ↦ slice C z f κ (m k)) = m ↦ L(slice C z f κ)(m k)`. It is meant for `L = ⊗_i T_i`
  with `U(n_i)`-equivariant `T_i` and functions `f` whose slices lie where the `T_i` are
  equivariant; this file proves no instance of it.
- `stageMap_apply`: under `IsSliceEquivariant C z L f`, the formula
  `stageMap C z L f (q κ) = χ_{C,z}(m_q) · L(slice C z f κ)(m_q)` holds for **every**
  `q ∈ P_C` and unitary `κ`. Proof: if `q κ = q' κ'` with `(q', κ')` the chosen factorization,
  then `p = q'⁻¹ q = κ' κ⁻¹ ∈ P_C ∩ K`, which is block diagonal with unitary blocks `k`
  (`compactLeviProjection`, `compactLeviEmbedding_projection`); then `κ' = ι(k) κ`,
  `m_q = m_{q'} k`, and the claim follows from `slice_leviEmbedding_mul`, the equivariance
  hypothesis and `χ_{C,z}(k) = 1`.
- `stageMap_mul_compact`: under the same hypothesis, for unitary `k₀`,
  `stageMap C z L f (g k₀) = stageMap C z L (f ∘ R_{k₀}) g`. In particular, if `L` is the
  same for `f` and its right translates, the induced map commutes with right translation by
  `K`.

## A refinement of the coarse shape

Let `D : BlockRefinement C` be a block shape `D_i` of each `n_i`, and `C.flatten D` the
flattened (fine) shape, with blocks indexed by pairs `(i, j)` through
`C.flattenBlockEquiv D`. Its Levi `M_flat = ∏_{i,j} GL_{n_{ij}}(F)` sits inside `M_C`:

- `coarseLevi D x` is the element of `M_C` whose `i`-th block is the block-diagonal matrix
  `ι_{D_i}(x_{i,·})` (via the Library's `Geometric.flattenedLeviEquiv` and
  `Geometric.flattenedLeviProductEquiv`); `leviEmbedding_coarseLevi` states that it has the same
  image in `GL_N(F)` as `x`.
- `mem_flatten_unipotentSubgroup_iff`: `u ∈ U_flat` if and only if `u ∈ P_C` and each block
  of its Levi component lies in the unipotent radical of `D_i` (the Library's
  `Parabolic.flattenedUnipotentComparison`).

The inducing characters factor along the refinement. With `logDet g = log |det g|_F`
(`logDet`; `inducingCharacter_eq_exp` writes `χ_{B,s}(m) = exp Σ_i (s_i + ρ_i) logDet(m_i)`,
`logDet_leviEmbedding`, `logDet_reindex`):

- `sum_flatten_size_filter` and `sum_lex` compute sums of the fine block sizes over sets of
  fine indices defined through the pair `(i, j)`, in particular over the fine indices
  lexicographically before or after `(i, j)`.
- `blockHalfExponent_flatten`: the half exponent of the fine block `(i, j)` is
  `ρ^{C}_i + ρ^{D_i}_j`. The blocks before (after) `(i, j)` are the blocks of the coarse blocks
  before (after) `i` together with the blocks of `D_i` before (after) `j`.
- `inducingCharacter_flatten`: for every fine parameter `s` and every coarse parameter `z`,

  `χ_{flat,s}(x) = χ_{C,z}(coarseLevi D x) · ∏_i χ_{D_i, s|_i − z_i}(x_{i,·})`,

  where `(s|_i − z_i)_j = s_{(i,j)} − z_i`. The parameter `z` is free: it only redistributes the
  exponent between the two stages.

For the induced map:

- `slice_flatten_stageMap`: under `IsSliceEquivariant C z L f`, for `q ∈ P_C`, unitary `κ` and
  `x ∈ M_flat`, the slice along the fine shape of `stageMap C z L f` at `q κ` is

  `x ↦ (∏_i χ_{D_i, s|_i − z_i}(x_{i,·}))⁻¹ · χ_{C,z}(m_q) · L(slice C z f κ)(coarseLevi D x · m_q)`.

  Proof: `ι_flat(x) q κ = (ι_C(coarseLevi D x) q) κ`, then `stageMap_apply` and
  `inducingCharacter_flatten`.
- `stageMap_unipotent`: under `IsSliceEquivariant C z L f`, if the values of `L` on the slices
  of `f` at unitary points are invariant under left translation by elements of `M_C` whose
  blocks lie in the unipotent radicals of the `D_i`, then `stageMap C z L f` is invariant under
  left translation by `U_flat`. Proof: write `u ∈ U_flat` as `u ∈ P_C` with Levi component `n`
  of that kind (`mem_flatten_unipotentSubgroup_iff`), so `u q κ = (u q) κ` with
  `m_{uq} = n m_q` and `χ_{C,z}(n) = 1`.

# Block restrictions of inductions of characters are principal series

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.LeviBlockRestriction`.

Let `B` be a block shape of `N` with block sizes `N_1, …, N_m`, Levi `M = ∏_i GL_{N_i}(F)` and
block embedding `ι : M → GL_N(F)`, and let `slice B s f g (m) = δ_s(m)⁻¹ f(ι(m) g)` be the slice of
`f` at `g` (the Library's `slice`, with `δ_s(m) = ∏_i |det m_i|^{s_i + ρ_i}` the inducing
character `inducingCharacter B s`). This module studies the slices of functions induced from the
Borel subgroup, that is, from the singleton blocks of `N`. Number the coordinates of the block `l`
as `(l, c)` with `0 ≤ c < N_l`; `B.index l c` is the corresponding coordinate of `N`. Let the
singleton blocks carry characters `χ̃_p` of `GL_1(F)` with `χ̃_{(l,c)}(x) = χ_{l,c}(x)` (hypothesis
`hχχ`), and let the singleton parameter be `s̃_{(l,c)} = s_l`. The module shows that the
restriction `x ↦ slice B s f κ (ι_l x)` of a slice at `κ ∈ K` to one block `l` lies in the
principal series of `GL_{N_l}(F)` of the characters `χ_{l,0}, …, χ_{l,N_l−1}` (the Library's
`principalSeries F N_l (χ l)`). This is the bookkeeping of the transitivity of induction
`Ind_B^G = Ind_P^G Ind_{B∩M}^M` at the level of functions, written for the Library's
normalizations.

## Main statements

The slice through a flat weight.

- `sliceExponent B s`: the exponent `t_i = −(s_i + ρ_i)`.
- `leviPower_sliceExponent s m`: the Levi power of this exponent is `δ_s(m)⁻¹`.
- `slice_eq_flat s f hκ m`: for `κ ∈ K`, `slice B s f κ (m)` equals the flat section
  `(blockFlatWeight F B).flat (sliceExponent B s) f` at `ι(m) κ`.

Smoothness.

- `blockLieEmbeddingLinear B l`: the embedding of the matrices of block `l` into the `N × N`
  matrices as an `ℝ`-linear map.
- `leviEmbedding_mulSingle_val l x`: the matrix of `ι(x at l)` is the identity plus the block
  embedding of `x − 1`.
- `contMDiff_leviEmbedding_mulSingle_mul l κ`: the map `x ↦ ι(x at l) κ` from `GL_{N_l}(F)` to
  `GL_N(F)` is smooth.
- `contMDiff_slice_mulSingle s hf hκ l`: for smooth `f` and `κ ∈ K`, the function
  `x ↦ slice B s f κ (ι_l x)` on `GL_{N_l}(F)` is smooth.

Characters and the Borel subgroup of a block.

- `inducingCharacter_mul'`: `δ_s` is multiplicative.
- `inducingCharacter_mulSingle s l y`: `δ_s(y at l) = |det y|^{s_l + ρ_l}` (normalized absolute
  value).
- `ofReal_prod_cpow S r hr z`: `(∏_{i∈S} r_i)^z = ∏_{i∈S} r_i^z` for nonnegative reals `r_i`.
- `normalizedDeterminantAbs_diagonalUnits a`: the normalized absolute determinant of a diagonal
  matrix is the product of the normalized absolute values of its entries.
- `normalizedDeterminantAbs_upperUnipotent hu`: it is `1` on upper unipotent matrices.
- `leviEmbedding_mulSingle_mem_upperUnipotent l hu`: the embedding of an upper unipotent matrix of
  block `l` is upper unipotent.
- `leviEmbedding_mulSingle_diagonalUnits l a`: the embedding of a diagonal matrix of block `l` is
  the diagonal matrix whose `(l, c)` entry is `a_c` and whose other entries are `1`.
- `index_val l c`: the coordinate `(l, c)` is `start_l + c`, with `start_l = N_1 + ⋯ + N_{l−1}`.
- `start_singletons p`: for the singleton shape, `start_p = p`.
- `blockHalfExponent_singletons_index l c`: the half-modulus exponent of the coordinate `(l, c)` of
  the Borel subgroup is `ρ_l + ((N_l − 1)/2 − c)`, that of the block plus that of the coordinate
  `c` in the Borel subgroup of `GL_{N_l}`.

Covariance. Here `χ̃_p` are characters of `GL_1(F)` with `v(g) = χ̃_p(g) v(1)` for the K-finite
vectors `v` of the singleton blocks `πt p` (hypothesis `hχt`).

- `characterInducingMultiplier_mulSingle_diagonal hχχ s l a`: on the diagonal element `ã` of the
  Borel subgroup with entries `a_c` at the coordinates `(l, c)` and `1` elsewhere, the character
  `∏_p |ã_p|^{s̃_p + ρ̃_p} χ̃_p(ã_p)` of the Borel induction equals
  `δ_s(diag(a) at l) · χ^{PS}_l(a)`, where `χ^{PS}_l = principalSeriesCharacter F N_l (χ l)` is
  `a ↦ ∏_c χ_{l,c}(a_c) |a_c|^{(N_l−1)/2 − c}`.
- `slice_mulSingle_covariance hχt hχχ s hf κ l a u x`: for `f` in the K-finite induced space
  `inducedKFinite πt s̃`,
  `slice B s f κ (ι_l(diag(a) u x)) = χ^{PS}_l(a) · slice B s f κ (ι_l x)` for every `κ`, every
  diagonal `diag(a)` and upper unipotent `u` of `GL_{N_l}(F)`, and every `x`.
- `slice_mulSingle_mem_principalSeries hχt hχχ s hf hκ l`: for such `f` and `κ ∈ K`, the function
  `x ↦ slice B s f κ (ι_l x)` lies in `principalSeries F N_l (χ l)`.

## Proofs

`leviPower_sliceExponent` and `slice_eq_flat`. For `t = sliceExponent B s` every factor of
`δ_{s+t}(m)` has exponent `0`, so `δ_{s+t}(m) = 1`; since `δ_{s+t} = δ_s · leviPower B t`
(the Library's `inducingCharacter_add`), `leviPower B t (m) = δ_s(m)⁻¹`. Unfolding the slice and
the flat section `FlatWeight.flat` then gives `slice_eq_flat`.

`contMDiff_slice_mulSingle`. By `leviEmbedding_mulSingle_val`, `x ↦ ι(x at l)` is the restriction
to `GL_{N_l}(F)` of an affine map of matrices (`blockLieEmbeddingLinear`), so
`x ↦ ι(x at l) κ` is smooth (`contMDiff_leviEmbedding_mulSingle_mul`). The flat section of a
smooth function is smooth (`smooth_flat` of `blockFlatWeight F B`), and by `slice_eq_flat` the
restricted slice is the composite of the two.

`inducingCharacter_mulSingle`. In `δ_s(y at l) = ∏_i |det (y at l)_i|^{s_i+ρ_i}` all factors with
`i ≠ l` are `1`.

`normalizedDeterminantAbs_diagonalUnits` and `normalizedDeterminantAbs_upperUnipotent`. The
determinant of a diagonal matrix is the product of its entries, and an upper unitriangular matrix
has determinant `1`.

`leviEmbedding_mulSingle_mem_upperUnipotent` and `leviEmbedding_mulSingle_diagonalUnits`. By
`leviEmbedding_mulSingle_val`, the entries of `ι(x at l)` outside the block `l` are those of the
identity, and those inside are the entries of `x`; the block `l` occupies an interval of
coordinates in increasing order (`index_val`), so upper unitriangular and diagonal matrices go to
upper unitriangular and diagonal matrices.

`blockHalfExponent_singletons_index`. Both half-modulus exponents are computed from the starting
coordinate by the Library's `blockHalfExponent_eq_rank`; with `start_singletons` and `index_val`
the identity is arithmetic.

`characterInducingMultiplier_mulSingle_diagonal`. The character of the Borel induction at a
diagonal element is the product over the coordinates `p` of `|ã_p|^{s̃_p + ρ̃_p} χ̃_p(ã_p)`. The
product is reindexed by the coordinates `(j, c)` of the blocks of `B`. For `j ≠ l` the entry is
`1` and the factor is `1`. For `j = l` the exponent is
`s_l + ρ_l + ((N_l − 1)/2 − c)` by `blockHalfExponent_singletons_index`, and splitting the complex
power at the sum gives the factor `|a_c|^{s_l+ρ_l}` of `δ_s(diag(a) at l)` (by
`inducingCharacter_mulSingle`, `normalizedDeterminantAbs_diagonalUnits` and `ofReal_prod_cpow`)
times the factor `χ_{l,c}(a_c) |a_c|^{(N_l−1)/2 − c}` of `χ^{PS}_l(a)`.

`slice_mulSingle_covariance`. Write `diag(a) u x at l` as the product of `diag(a) at l`,
`u at l` and `x at l` in the Levi. The embedding of `diag(a) at l` is the singleton-Levi element
`ã`, and the embedding of `u at l` lies in the unipotent radical of the Borel subgroup. The
character covariance of K-finite induced functions (`inducedKFinite_character_covariance`) moves
`ã` out of `f` with the factor of `characterInducingMultiplier_mulSingle_diagonal`, and left
invariance of `f` under the unipotent radical removes `u`. In the slice, `δ_s` of the product is
`δ_s(diag(a) at l) · 1 · δ_s(x at l)`, so the factor `δ_s(diag(a) at l)` cancels and
`χ^{PS}_l(a)` remains.

`slice_mulSingle_mem_principalSeries` combines `contMDiff_slice_mulSingle` with
`slice_mulSingle_covariance`.

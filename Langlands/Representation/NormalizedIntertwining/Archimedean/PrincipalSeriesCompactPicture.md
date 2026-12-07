# The compact picture of inductions of characters

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.PrincipalSeriesCompactPicture`.

Fix a field `F` with `RCLike F` (`ℝ` or `ℂ`), a block shape `B` of `N`, and blocks `π_i`
(module `Archimedean.Basic`). Suppose there are functions `χ_i` on `GL_{N_i}(F)` with
`χ_i(1) = 1` such that every `K`-finite function of `π_i` is a multiple of `χ_i`. By the module
`Archimedean.GLOneBlockCharacter` (`GLOneBlock.exists_character`), irreducible admissible blocks
of `GL_1(F)` satisfy this with characters `χ_i`; in that case `I(π, s)` is a principal series.

## Main results

- `slice_eq_prod`: for a `K`-finite `f ∈ I(π, s)` (`inducedKFinite π s`) and `k ∈ K`, the slice
  of `f` at `k` (`slice B s f k`, the function
  `m ↦ (∏_i |det m_i|_F^{s_i} δ_P(m)^{1/2})⁻¹ f(m k)` on the block Levi) is
  `m ↦ f(k) ∏_i χ_i(m_i)`.
- `apply_leviEmbedding_mul_mul`: for `m` in the block Levi, `u` in the unipotent radical of the
  standard upper block parabolic and `k ∈ K`,
  `f(m u k) = (∏_i |det m_i|_F^{s_i} δ_P(m)^{1/2}) (∏_i χ_i(m_i)) f(k)`, with the first factor
  `inducingCharacter B s m`.

In the principal-series case, then, the compact picture `compactRestriction f` of the module
`Archimedean.Basic` is `k ↦ f(k) ∏_i χ_i`. Every `g ∈ GL_N(F)` is `m u k` (Iwasawa
decomposition), so `f` is determined by its restriction to `K`.

## Proof as implemented

Write `φ` for the slice of `f` at `k`. Taking the empty word in the definition of
`inducedSpace` shows that `f` is invariant under left translation by the unipotent radical and
that `φ` lies in `leviProduct π`.

1. `update_mem_space`: fix all Levi coordinates but the `l`-th. Then `leviProduct π`, the span
   of products `∏_i v_i(m_i)` with `v_i ∈ π_i`, maps into the space of `π_l`. On a generating
   product the result is the multiple `(∏_{i ≠ l} v_i(m_i)) v_l` (`prod_update`).
2. `update_slice_mem_kFinite`: the resulting function `ψ(y) = φ(m with m_l := y)` is also
   `K_l`-finite. Right translation of `ψ` by `k_l ∈ K_l` is right translation of `φ` by the
   compact Levi element `q` with `q_l = k_l` and all other coordinates `1`
   (`update_mul_mulSingle`). By `slice_mul_unitary`, this is the slice of `f` at `q k`. The
   inducing character is unchanged by compact Levi elements because `|det q_i|_F = 1`
   (`normalizedDeterminantAbs_eq_one`, from `Matrix.det_of_mem_unitary`), and `q k ∈ K`
   (`leviEmbedding_mem_unitaryCompact`). By `slice_rightTranslation_one`, the slice of `f` at
   `q k` is the slice at `1` of `R(q k) f`. So the translates of `ψ` lie in the image, under a
   fixed linear map (`sliceOne` followed by fixing coordinates), of the finite-dimensional
   span of the `K`-translates of `f`.
3. `slice_eq_prod`: by hypothesis `ψ = c χ_l`, and `c = ψ(1)` because `χ_l(1) = 1`. Hence
   `φ(m) = φ(m with m_l := 1) χ_l(m_l)` for every `m` and `l`. Induction over the set of
   coordinates not yet set to `1` gives `φ(m) = φ(1) ∏_i χ_i(m_i)`, and `φ(1) = f(k)`.
4. `apply_leviEmbedding_mul_mul`: `m u m⁻¹` lies in the unipotent radical
   (`leviEmbedding_conj_mem_unipotentSubgroup`, normality of the radical in the parabolic), so
   `f(m u k) = f(m k)`. By the definition of the slice, `f(m k)` is the inducing character
   times `φ(m)`, and the inducing character does not vanish (`inducingCharacter_ne_zero`).

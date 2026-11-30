# The two-block section of an orthogonal profile

Module `Langlands.Global.Factors.RealTwoBlockJacquetSection`, namespace
`Langlands.Global.CuspidalPairEisenstein.LocalJacquet.RealTwoBlock`. It states no `Prop`-valued
statement. Write `N = r + t + 2`, `P = MU` for the upper parabolic of `GL_N(ℝ)` with blocks
`r + 1` and `t + 1`, `kpart` and `bpart` for the Iwasawa coordinates of `RealIwasawa`, and
`leviOf g` for the Levi component of `bpart g` (module `RealTwoBlockJacquetGeometry`).

## Levi and orthogonal blocks

- `leviPair g₁ g₂` is the Levi element `diag(g₁, g₂)` (through `Shahidi.twoBlockLeviEquiv`).
  `leviPair_eta` and `leviPair_mul` record its algebra; the `leviEmbedding_entry_*` lemmas its
  entries; `continuous_leviPair` its continuity.
- `compactLevi (κ₁, κ₂)` is `diag(κ₁, κ₂)` in `O(N)`. It is a continuous homomorphism
  (`compactLevi_mul`, `continuous_compactLevi`).
- `profileSlice φ k (κ₁, κ₂) = φ(diag(κ₁, κ₂) k)` for a function `φ` on `O(N)`.
- `blockCat f₁ f₂` concatenates data on the two blocks (`blockCat_index_zero`, `blockCat_index_one`).
  For a parity vector `blockCat p₁ p₂`, the sign lemmas `compactLevi_signDiagonal_left/right`,
  `sign_prod_blockCat_left/right` compare sign characters on the blocks and on `O(N)`.
- `finiteDimensional_slices`: for a function `φ` with finite-dimensional span of right translates,
  every family of functions `x ↦ φ(c(x) g_i)` spans a finite-dimensional space.
- `isLeviProfile_profileSlice`: if `φ` is a compact profile of parity `blockCat p₁ p₂`, then every
  `profileSlice φ k` is a Levi profile (`IsLeviProfile p₁ p₂`, module `RealTwoBlockJacquetLevi`).

## The section

`kpartU g` is the orthogonal factor `kpart g` as an element of `Matrix.unitaryGroup`. The section
attached to `φ`, block exponents `z₁`, `z₂` and an additive parameter `a` is

  `twoBlockSection a p₁ p₂ z₁ z₂ φ g = √δ_P(leviOf g) · leviMap a p₁ p₂ z₁ z₂ (profileSlice φ (kpartU g)) (leviOf g)`,

where `leviMap` is the Levi coefficient of `RealTwoBlockJacquetLevi` evaluated at the two blocks
of `leviOf g`.

- `twoBlockSection_unipotent_mul`: left invariance under the unipotent radical `U`, since `U` does
  not change `leviOf` or `kpart` (`leviOf_unipotent_mul`, `kpart_upper_mul`).
- `kpartU_mul_unitary`, `twoBlockSection_mul_unitary`: right translation by `k ∈ O(N)` is the section
  of the translated profile `x ↦ φ(x k)`.
- `kpartU_leviEmbedding_mul`, `leviModulus_leviBpart`, `normalizedSlice_twoBlockSection`: for
  `k ∈ O(N)` the normalized slice `m ↦ δ_P(m)^(-1/2) f(m k)` is `m ↦ leviMap(profileSlice φ k)(m)`.
  The orthogonal blocks of `m` move into the profile by `leviMap_translate`.
- `twoBlockSection_add`, `twoBlockSection_smul`: linearity in `φ`.
  `finiteDimensional_twoBlockSection`: the right `O(N)`-translates of the section span a
  finite-dimensional space, because they are the sections of the translates of `φ`.

The construction is the compact picture of normalized parabolic induction from the Levi Whittaker
coefficients, as in the induced representations of Shahidi, *Whittaker models for real groups*,
Duke Math. J. 47 (1980), §3, p. 120 (PDF p. 22). The formalization is internal.

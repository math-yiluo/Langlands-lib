# The induced section of a compact profile

Module `Langlands.Global.RankinSelberg.ComplexTwoBlockSection`, namespace
`Langlands.Global.RankinSelbergGlobal.ComplexTwoBlockSection`. It states no `Prop`-valued statement.

For a compact profile `φ` of `U(N)` of weights `join l₁ l₂`, block exponents `q₁`, `q₂` and
`G ∈ translates φ`, the section is

`sectionMap μ a hφ q₁ q₂ G (g) = δ_P(m(g))^(1/2) · Λ_q[G(· κ̂(g))](m(g))`,

with `κ̂(g)` the unitary Iwasawa factor, `m(g)` the Levi part of `g κ̂(g)⁻¹`, and `Λ_q` the Levi
functional `ComplexTwoBlockLevi.leviFunctional`. It is linear in `G`; `translateIn φ k` is right
translation inside `translates φ`. `inducedSection μ a hφ q₁ q₂` is the section of `φ` itself.

- `sectionMap_mul_unitary`: `f_G(g k) = f_{G(· k)}(g)` for unitary `k`.
- `sectionMap_unipotent_mul`: `f_G(v g) = f_G(g)` for `v` in the unipotent radical of `P`.
- `sectionMap_leviEmbedding_mul`, `normalizedSlice_sectionMap`: `f_G(diag(m₁, m₂) k) =
  δ_P(m)^(1/2) Λ_q[G(· k)](m)`, so the normalized slice of `f_G` at `k` is `Λ_q[G(· k)]`. The proof
  uses `κ̂(diag(m₁, m₂) k) = diag(κ̂(m₁), κ̂(m₂)) k`, the formula for `m(diag(m₁, m₂) k)` and the
  equivariance `leviFunctional_translate`.
- `sectionMap_expand`: with a reproducing system `(K', e)` of `translates φ`,
  `f_G(g) = ∑_{k ∈ K'} G(k κ̂(g)) · δ_P(m(g))^(1/2) Λ_q[e k](m(g))`.
- `contMDiff_sectionMap`: `f_G` is smooth on the real Lie group `GL_N(ℂ)`. By the expansion, `f_G`
  is the restriction of a finite sum of products of smooth functions on the invertible matrices
  (`ComplexTwoBlockSmooth`), and `Langlands.Archimedean.contMDiff_of_contDiffOn` applies.
- `isInducedSection`: `inducedSection μ a hφ q₁ q₂` satisfies `LocalJacquet.IsInducedSection` for
  the product span of `complexWhittakerModel r (characterList l₁ q₁) a` and
  `complexWhittakerModel t (characterList l₂ q₂) a`: smoothness, left invariance under the unipotent
  radical, slices in the product of the exact models (`leviFunctional_mem`), and
  finite-dimensionality of the span of right `U(N)`-translates (they lie in the image of the linear
  map `sectionMap` on the finite-dimensional `translates φ`).

This is the section of `Ind_P^G` attached to a principal-series vector by induction in stages
(Shahidi, *On certain L-functions*, Amer. J. Math. 103 (1981), p. 333); the formula through the
Iwasawa factors is internal.

# Injectivity and image of a restriction map with a trace

`Langlands/LinearAlgebra/TraceRangeInvariants.lean`, namespace `Langlands.LinearAlgebra`.
The file imports only Mathlib.

The linear algebra behind finite Galois descent with a trace: if a restriction map
`r : V → W` has a trace `t : W → V` such that `t ∘ r` is a nonzero multiple of the identity and
`r ∘ t` is a nonzero multiple of the sum of the translations over a set of coset
representatives, and the translations fix the image of `r`, then `r` is injective and its image is
exactly the set of vectors fixed by all translations. The second lemma states the same conclusion
for maps over a field `Λ` of characteristic zero that are nonzero scalar multiples of extensions of
scalars of maps of `R`-modules satisfying the trace identities with natural-number multiples.

## Declarations

- `injective_and_range_eq_fixed r t h rep c c' hc hc' h1 h2 h3`: let `K` be a field, `ι` a
  finite type, `r : V →ₗ[K] W`, `t : W →ₗ[K] V`, `h : G → (W →ₗ[K] W)` and `rep : ι → G`. If
  `c ≠ 0`, `c' * #ι ≠ 0`, `t ∘ₗ r = c • id`, `r ∘ₗ t = c' • ∑ i, h (rep i)` and
  `h g ∘ₗ r = r` for all `g`, then `r` is injective and `Set.range r = {y | ∀ g, h g y = y}`.
- `baseChange_nsmul`, `baseChange_sum`: `LinearMap.baseChange A` commutes with natural multiples
  and with finite sums.
- `injective_and_range_eq_fixed_of_baseChange`: let `R` be a commutative ring and `Λ` a field of
  characteristic zero with an `R`-algebra structure, and `ι` finite and nonempty. Let
  `R₀ : X ⟶ Y`, `τ : Y ⟶ X` and `S : G → (Y ⟶ Y)` be maps in `ModuleCat R`, `rep : ι → G`, and
  `N₁, N₂` nonzero natural numbers with `R₀ ≫ τ = N₁ • 𝟙 X` and
  `τ ≫ R₀ = N₂ • ∑ i, S (rep i)`. If `r = c_r • (R₀.hom.baseChange Λ)` and
  `h g = c_h • ((S g).hom.baseChange Λ)` for nonzero `c_r, c_h : Λ`, and `h g ∘ₗ r = r` for all
  `g`, then `r` is injective and `Set.range r = {y | ∀ g, h g y = y}`.

## Proofs

`injective_and_range_eq_fixed`. Injectivity: `t (r x) = c • x` and `c ≠ 0`. The image is
fixed by `h3`. Conversely, if `y` is fixed by every `h g`, the sum `∑ i, h (rep i) y` is
`#ι • y`, so `r (t y) = (c' * #ι) • y` and `y = r ((c' * #ι)⁻¹ • t y)`.

`injective_and_range_eq_fixed_of_baseChange` applies the first lemma to `r`, the trace
`τ.hom.baseChange Λ`, `c = c_r * N₁` and `c' = c_r * N₂ * c_h⁻¹`. The two trace identities over
`Λ` follow from those over `R` because extension of scalars is functorial
(`LinearMap.baseChange_comp`, `LinearMap.baseChange_id`) and additive (`baseChange_nsmul`,
`baseChange_sum`), with `(S g).hom.baseChange Λ = c_h⁻¹ • h g`. The nonvanishing of `c` and of
`c' * #ι` uses that `Λ` has characteristic zero and `ι` is nonempty.

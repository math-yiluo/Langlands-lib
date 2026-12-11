# Injectivity of the product Satake transform of the relative similitude groups

Module `Langlands.BaseChange.Unitary.SimilitudeChartSatakeInjectivity`. It states one
proposition and proves nothing.

## Statement

`ProductSatakeInjectivity D` takes a chart datum `D : SimilitudeChartDatum F n` (module
`SimilitudeChartGroup`). Here `F₀` is a nonarchimedean local field of characteristic zero,
`I` is a finite nonempty index type, each `F i` is a nonarchimedean local field of
characteristic zero with an `F₀`-algebra structure, and `n ≠ 0`. In `SimilitudeChartGroup`:

- `D.P₀ = ∏_i G_i` is the product of the base unramified unitary similitude groups
  `G_i = (D.relative i).base.G`.
- `D.K₀ = ∏_i K_i` is the product of their hyperspecial levels.
- `D.T₀ = ∏_i T_i` is the product of the diagonal tori, with the product Haar measure of the
  torus measures `torusHaar`. Each of these gives `T_i ∩ K_i` volume one.
- `D.N₀ = ∏_i N_i` is the product of the upper unitriangular radicals, with the product of the
  measures `radicalHaar`.

An unramified character of the product torus (`D.UnramifiedProductCharacter`) is a
homomorphism `χ : D.T₀ → ℂˣ` with `χ(t) = 1` whenever the image of `t` in `D.P₀` lies in
`D.K₀`. The normalized Satake transform (`D.satakeTransform₀`) of a function `f` on `D.P₀` is

`S f (χ) = ∫_{T₀} ( ∫_{N₀} f(t u) du ) · ∏_i δ_i(t_i)^{1/2} · χ(t) dt`,

where `δ_i` is the modulus of conjugation by `T_i` on `N_i` (`borelModulus`).

The proposition says the following. Let `f` be a locally constant, compactly supported
complex function on `D.P₀`, invariant under `D.K₀` on both sides. If `S f (χ) = 0` for every
unramified character `χ` of `D.T₀`, then `f = 0`.

## Mathematical origin

Each `G_i` is the group of similitudes of the antidiagonal Hermitian form over an unramified
quadratic étale algebra of `F i`. Its diagonal subgroup `T_i` is the centralizer of a maximal
split torus. Its upper triangular subgroup is a Borel subgroup with unipotent radical `N_i`.
The level `K_i` is the stabilizer of the standard integral lattice, which is hyperspecial.
The same holds for the product group, whose rational points form `D.P₀`, with the product
level, torus and radical.

Cartier, *Representations of p-adic groups: a survey*, Corvallis Part I (1979), §4.2,
Theorem 4.1 (printed p. 148), proves that the Satake map `f ↦ S f`, which sends `f` to the
function `m ↦ δ(m)^{1/2} ∫_N f(m u) du` on `M/(M ∩ K)`, is a bijection from the spherical Hecke
algebra onto the Weyl-invariant part of the group algebra `ℂ[M/(M ∩ K)]`. In that theorem `M`
is the centralizer of a maximal split torus, here the diagonal torus. Its proof uses the
Cartan decomposition and the triangularity of the coefficients `c(λ, λ')` in the basis of
double cosets. The character `χ ↦ ∫_M S f(m) χ(m) dm` of the same section (printed p. 149)
is the transform used here. Unramified characters separate the points of the lattice
`M/(M ∩ K)`. By linear independence of characters, a finitely supported function on this
lattice is zero when its integrals against all unramified characters vanish. Together with
Cartier's injectivity, this gives the proposition.

## Role

The last clause of `ChartSatakeComparison` (module `SimilitudeChartGroup`) asserts that a chart
function in a chart Satake norm pair vanishes at points whose multiplier is not a norm. It
follows from this proposition. Twisting by an unramified character of the multiplier
valuation that is trivial on the norm lattice leaves the Satake transforms of the extended
spherical functions unchanged. By injectivity, the twisted function equals the original one,
so it vanishes off the norm lattice.

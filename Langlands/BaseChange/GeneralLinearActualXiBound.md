# The spherical function of actual `GL_N` and the minor weight

Lean module: `Langlands.BaseChange.GeneralLinearActualXiBound`, namespace
`Langlands.BaseChange.GeneralLinearActual`. For the actual group `G F N` of
`Langlands.BaseChange.GeneralLinearActualPoints` the module fixes a minimal parabolic and a
maximal compact subgroup, and proves that Harish-Chandra's spherical function `Ξ` is bounded by
the minor weight times a power of `1 + σ`:

`exists_rationalXi_le`: for `0 < N` there are `D : ℕ` and `C > 0` with

`rationalXi (isCompact_K₀ F N) (isIwasawaPair_K₀ F N) g ≤
  C · minorSphericalWeight F N (e F N g) · (1 + matrixHeight F N (e F N g))^D`

for every rational point `g`.

## Data

- `ν₀ F N` is the published cocharacter `Aubert.General.RationalPointFamily.GL.upperCocharacter F N`
  of the diagonal torus; `ν₀_strictAnti` (its coordinates are strictly decreasing) and
  `ν₀_generic` (it is generic) are the published `upperCocharacter_strictAnti` and
  `upperCocharacter_generic`. Its minimal parabolic is the upper triangular Borel subgroup.
- `K₀ F N` is the group of integral points of
  `GroupScheme.GeneralLinear.standardIntegralModel 𝒪[F] F (Fin N)`, that is `GL_N(𝒪)`.
  `K₀_props` is the published `BruhatTits.SpecialCompact.generalLinearIntegralIwasawa`: `K₀` is a
  maximal compact open subgroup and the Iwasawa product equalities hold for it and the minimal
  parabolic points. `isCompact_K₀`, `isOpen_K₀` and `isIwasawaPair_K₀` (from
  `HarishChandraSchwartz.isIwasawaPair_of_pointProductEqualities`) extract the hypotheses that
  `rationalXi` and the bounds below need.
- `mem_K₀_iff`: `g ∈ K₀ F N` exactly when `e F N g ∈ integralGL F N`
  (`GroupScheme.GeneralLinear.mem_standardIntegralModel_integralPoints_iff`).
- `uniformizer_isUniformizingElement`, `abs_uniformizer_lt_one`: the unit
  `SplitTorusValuation.uniformizerUnit F` is a uniformizing element for the valuation of `F` in
  the sense of `Langlands.GeneralLinear.Iwasawa.IsUniformizingElement` (its valuation is less
  than `1`, and the valuation of every nonzero element is an integer power of its valuation;
  both follow from its normalized valuation `exp (-1)`), and its absolute value is
  `q⁻¹ < 1`.

## Proof of `exists_rationalXi_le`

1. The published `HarishChandraSchwartz.rationalXiGlobalUpperBound` (a global form of the upper
   bound of Waldspurger's Lemma II.1.1, as used in the proof of his Lemma II.4.4), applied with the published `GL_N` instances
   `HarishChandraSchwartz.generalLinearSimultaneousBasis` and
   `HarishChandraSchwartz.generalLinearCartanCovering` and with `ρ F N`, gives `D` and `C > 0`
   with `Ξ(g) ≤ C · φ(g) · (1 + rationalHeight (ρ F N) g)^D`, where `φ` is the Iwasawa weight
   `HarishChandraSchwartz.iwasawaWeight` of the minimal modulus `δ₀`
   (`HarishChandraSchwartz.rationalMinimalModulus`).
2. The matrix Cartan decomposition `Langlands.GeneralLinear.Cartan.cartanDecomposition` writes
   `e F N g = k₁ t k₂` with `k₁, k₂ ∈ integralGL F N` and `t = diag(ϖ^{λ_1}, …, ϖ^{λ_N})`,
   `λ` antitone. Then `g = k₁' m k₂'` with `m = (e F N)⁻¹ t` and `k₁', k₂' ∈ K₀ F N`.
3. `Ξ`, the weight and the height are bi-invariant: `HarishChandraSchwartz.rationalXi_mul_mul`,
   `minorSphericalWeight_integral_mul_mul` and `matrixHeight_integral_mul_mul`. So it suffices to
   bound at `m`, and `rationalHeight (ρ F N) m = matrixHeight F N t` by `rationalHeight_ρ`.
4. `m` lies in the minimal parabolic points (`mem_standardParabolicPoints_iff` and
   `diagonalUnits_mem_finestShape_parabolic`), so by `HarishChandraSchwartz.iwasawaWeight_mul`
   and `rationalMinimalModulus_eq_one` (the modulus is `1` on `P₀(F) ∩ K₀`, where `P₀(F)` is the
   group of points of the minimal parabolic subgroup) `φ(m) = δ₀(m)^{1/2}`.
5. `rationalMinimalModulus_eq_leviModulus` and `leviModulus_finestShape_diagonal` give
   `δ₀(m) = ∏_{i<j} |ϖ^{λ_i}| / |ϖ^{λ_j}|`. Since `|ϖ| < 1` and `λ` is antitone, the absolute
   values `|ϖ^{λ_i}|` increase, and `prod_div_le_minorSphericalWeight_sq` gives
   `δ₀(m) ≤ minorSphericalWeight F N t ^ 2`, hence `φ(m) ≤ minorSphericalWeight F N t`.
6. Combining, `Ξ(g) = Ξ(m) ≤ C · minorSphericalWeight F N (e F N g) ·
   (1 + matrixHeight F N (e F N g))^D`.

## Source

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques, d'après Harish-Chandra*,
J. Inst. Math. Jussieu 2 (2003), 235–333, literature ID `waldspurger-2003-plancherel`: I.1 (4),
printed p. 241 (Cartan decomposition); II.1 and Lemma II.1.1, printed pp. 250–251 (`Ξ` and its
upper bound `Ξ(m) ≤ C δ₀(m)^{1/2} (1 + σ(m))^d` on the closed chamber). The module proves the
upper half of the comparison between `Ξ` and `minorSphericalWeight` described in
`GeneralLinearSchwartzWeights.md`.

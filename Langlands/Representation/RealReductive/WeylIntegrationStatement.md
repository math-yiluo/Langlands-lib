# The Weyl integration formula on `⁰G`

Module `Langlands.Representation.RealReductive.WeylIntegrationStatement`, namespace
`Langlands.RealReductive`. Let `R : RealReductiveGroup 𝔸 G` be a linear real reductive group
(module `Langlands.Representation.RealReductive.Basic`) with Lie algebra `𝔤 = R.lieAlgebra`
and the group `⁰G = R.zeroGroup`, with its Borel measurable structure from the module
`Langlands.Representation.RealReductive.OrbitalIntegral`. The module uses the Cartan
subalgebras, Cartan subgroups `H = R.cartanSubgroup 𝔥 ≤ ⁰G`, θ-stability and Weyl groups
`W(⁰G, H) = R.cartanWeylGroup 𝔥` of the module
`Langlands.Representation.RealReductive.Cartan`, the hypothesis `R.IsConnectedRealPoints`
of the module `Langlands.Representation.RealReductive.InnerType`, the Weyl discriminant
`R.weylDiscriminant : G → ℝ` of the module `Langlands.Representation.RealReductive.Regular`,
and the left coset spaces `LeftQuotient H`, the descent `descend` and the compatible quotient
measures `IsCompatible` of the namespace `Langlands.QuotientIntegration` (modules
`Langlands.Group.LeftQuotient` and `Langlands.Analysis.Local.QuotientMeasure`).

The proposition `WeylIntegrationStatement` is the item S14.2 of the design note
`notes/representation/real-reductive-groups-design.md` (work package WP14). The module
states it and does not prove it.

## The quotient convention

The Library's `LeftQuotient H` is the space `H\Γ` of right cosets `H x`. A function on `Γ`
descends to it when it is invariant under left multiplication by `H`. The orbit integrand
`x ↦ f(x⁻¹ h x)` is such a function when `H` centralizes `h`, and
`gH ↦ H g⁻¹` identifies `Γ/H` with `H\Γ`, carrying `g ↦ f(g h g⁻¹)` to `x ↦ f(x⁻¹ h x)`,
`x = g⁻¹`. So `∫_{⁰G/H} f(g h g⁻¹) dġ` is written as `∫_{H\⁰G} f(x⁻¹ h x) dν(H x)`.
The measures `ν` on `H\⁰G` compatible with Haar measures on `⁰G` and `H` (Weil's formula
`∫_{H\⁰G} ∫_H φ(k x) dk dν(H x) = ∫_{⁰G} φ`, `IsCompatible`) correspond under the inversion
`gH ↦ H g⁻¹` to the invariant measures on `⁰G/H` normalized by the analogous formula, since
`⁰G` and `H` are unimodular.

## Definitions

- `conj_left_mul_of_mem_centralizer` (for any group `Γ`): if `H ≤ Z_Γ(h)` then
  `f((c x)⁻¹ h (c x)) = f(x⁻¹ h x)` for `c ∈ H`.
- `centralizingOrbitFunction H h f : LeftQuotient H → ℂ`, for a subgroup `H` of a group `Γ`,
  `h ∈ Γ` and `f : Γ → ℂ`: when `H ≤ Z_Γ(h)`, the descent of `x ↦ f(x⁻¹ h x)` to `H\Γ`;
  otherwise the zero function (a classical case split on `H ≤ Z_Γ(h)`).
  `centralizingOrbitFunction_mk` gives its value `f(x⁻¹ h x)` at `H x` when `H ≤ Z_Γ(h)`.
- `cartanQuotientMeasurableSpace 𝔥`, `cartanQuotientBorelSpace 𝔥` (scoped instances): the
  Borel measurable structure of the quotient topology on `H\⁰G`, `H = R.cartanSubgroup 𝔥`.
- `cartanOrbitalIntegral 𝔥 ν h f : ℂ`, for a measure `ν` on `H\⁰G`, `h ∈ ⁰G` and
  `f : ⁰G → ℂ`: the Bochner integral `∫ centralizingOrbitFunction H h f dν`, that is
  `∫_{H\⁰G} f(x⁻¹ h x) dν(H x)` when `H` centralizes `h` and the integrand is
  `ν`-integrable, and `0` otherwise (Mathlib's convention for non-integrable functions).

## The statement

`WeylIntegrationStatement : Prop` says: for all universes and every
`R : RealReductiveGroup 𝔸 G` with `R.IsConnectedRealPoints`, let `𝔥_1, …, 𝔥_r` be
θ-stable Cartan subalgebras (`R.IsThetaStableCartan`) with Cartan subgroups
`H_j = R.cartanSubgroup 𝔥_j` such that

- no two are conjugate: if `g H_i g⁻¹ = H_j` for some `g ∈ ⁰G` then `i = j`;
- every Cartan subgroup is conjugate to one of them: for every Cartan subalgebra `𝔥'` there
  are `j` and `g ∈ ⁰G` with `g (R.cartanSubgroup 𝔥') g⁻¹ = H_j`.

Let `μ` be a Haar measure on `⁰G`, `μ_j` a Haar measure on `H_j` that is also right
invariant, and `ν_j` a measure on `H_j\⁰G` with `IsCompatible H_j μ μ_j ν_j`. Then for
every `μ`-integrable `f : ⁰G → ℂ`:

- for every `j`, for `μ_j`-almost every `h ∈ H_j` the function
  `centralizingOrbitFunction H_j h f` is `ν_j`-integrable, and
  `h ↦ |D(h)| ∫ |centralizingOrbitFunction H_j h f| dν_j` is `μ_j`-integrable, where
  `D = R.weylDiscriminant`;
- `∫_{⁰G} f dμ = Σ_j |W(⁰G, H_j)|⁻¹ ∫_{H_j} |D(h)| · cartanOrbitalIntegral 𝔥_j ν_j h f dμ_j(h)`,
  with `|W(⁰G, H_j)|` the cardinality `Nat.card (R.cartanWeylGroup 𝔥_j)`.

By the quotient convention above, the last line is
`∫_{⁰G} f dμ = Σ_j |W(⁰G, H_j)|⁻¹ ∫_{H_j} |D(h)| ∫_{⁰G/H_j} f(g h g⁻¹) dν_j(ġ) dμ_j(h)`,
and the first item is the absolute convergence of the iterated integrals.

### Reading of the encoding

- The integrand is the intended one: a θ-stable Cartan subgroup `H_j` is abelian under
  connected real points (item S14.1(b) of the design note
  `notes/representation/real-reductive-groups-design.md`: writing `G = 𝐆(ℝ)` with `𝐆`
  connected, `H_j = 𝐓(ℝ) ∩ ⁰G` for the maximal torus `𝐓` with Lie algebra `𝔥_j ⊗ ℂ`,
  because `Z_𝐆(Lie 𝐓) = 𝐓`), so `H_j` centralizes
  every `h ∈ H_j` and `centralizingOrbitFunction H_j h f` is the descent of
  `x ↦ f(x⁻¹ h x)`. The case split in its definition only gives the function a value outside
  this situation.
- The Weyl discriminant: `R.weylDiscriminant g` is the coefficient `D_ℓ(g)` of `t^ℓ` in
  `det((t + 1) − Ad g)`, `ℓ` the least degree whose coefficient is nonzero somewhere on `G⁰`.
  This is the coefficient of Wallach 1988, 2.4.4, printed p. 63, who writes
  `det(tI − (Ad g − I)) = Σ_j t^j d_j(g)` and `d = d_ℓ` with `ℓ = rank 𝔤_ℂ`. Its
  nonvanishing is Knapp's regularity criterion (1986, §V.4, printed p. 130, before
  Theorem 5.22): `1` is a root of multiplicity exactly the rank of the characteristic
  polynomial of `Ad(g)`. For `h ∈ H_j`
  the operator `Ad h` is the identity on `𝔥_j`, which has dimension `ℓ`, so
  `D(h) = det((1 − Ad h)|_{𝔤/𝔥_j})`, the expression of the design note.
- The right invariance of `μ_j` is required by `IsCompatible`. It is no restriction here,
  because `H_j` is abelian, so every Haar measure on `H_j` is right invariant. Compatible
  measures `ν_j` exist because `⁰G` and the closed subgroup `H_j` are unimodular; the
  statement is a property of every such choice and does not assert existence.
- The representatives are indexed by `Fin r`, and the conjugacy conditions make
  `j ↦ H_j` a bijection onto the `⁰G`-conjugacy classes of Cartan subgroups of `⁰G`.

## Sources and comparison

- Wallach, *Real Reductive Groups I* (1988), 2.4.4, printed p. 63 (§2.4, pp. 60–64). From
  2.4.2, printed p. 61, Wallach assumes that `G` is of inner type; 2.4.3 continues these
  assumptions and 2.4.4 retains its notation. In this setting 2.4.4 gives
  `∫_G f(g) dg = Σ_j m_j ∫_{H_j} |d(h_j)| ∫_{G/H_j} f(g h_j g⁻¹)
  d(gH_j) dh_j` for `f ∈ C_c(G)` with positive constants `m_j`; the proof uses the map
  `(gH, h) ↦ g h g⁻¹` on `G/H_j × H_j'`, whose Jacobian is `|d(h)|` up to sign, as in the
  proof of the Lie algebra formula 2.4.3, printed p. 63 (the representatives and Weyl
  groups are set up on p. 62), where the analogous map is a `|W|`-fold covering of its
  range. In 7.4.1, printed p. 243, for `G` of inner type, the proof of 2.4.4 gives, for
  each Cartan subgroup `H`, the integral of `f` over the open set `G[H']` of conjugates of
  `H' = {h ∈ H : det((I − Ad h)|_{𝔤/𝔥}) ≠ 0}` as
  `w⁻¹ ∫_H |det((I − Ad h)|_{𝔤/𝔥})| ∫_{G/H} f(g h g⁻¹) d(gH) dh`, with `w = |N(H)/H|` and the
  quotient invariant measure on `G/H`. Summing over the classes of Cartan subgroups gives
  the statement's constants `|W(⁰G, H_j)|⁻¹`; the statement is the formula on `⁰G`, as the
  design note fixes for WP14. The statement integrates over `⁰G/H_j` (as `H_j\⁰G`) under
  connected real points, where the θ-stable Cartan subgroups are abelian (see "Reading of
  the encoding" and "Scope" below), so that `g ↦ f(g h g⁻¹)` is right `H_j`-invariant for
  every `h ∈ H_j`.
- Knapp, *Representation Theory of Semisimple Groups* (1986), Proposition 5.27, printed
  p. 141 (§V.6, pp. 137–141), for a linear connected reductive `G`: with invariant measures
  on `H_j` and `G/H_j` normalized by `∫_G f = ∫_{G/H_j} ∫_{H_j} f(gh) dh dġ`,
  `∫_G F = Σ_j |W(H_j : G)|⁻¹ ∫_{G/H_j × H_j} F(g h g⁻¹) |D_{H_j}(h)|² dh dġ`. The weight
  `|D_{H_j}(h)|²` is defined without further assumptions, as Knapp's Remarks following
  Proposition 5.27 on the same page note: it is
  `∏_{α > 0} |(1 − ξ_α(h))(1 − ξ_α(h)⁻¹)|`, which involves only the root characters `ξ_α`.
  Since `ξ_{−α} = ξ_α⁻¹` and the root spaces are one-dimensional, this product equals
  `|det((1 − Ad h)|_{𝔤/𝔥_j})|`, the statement's `|D(h)|`. The Weyl denominator itself,
  `D_{H_j}(h) = ξ_δ(h) ∏_{α > 0} (1 − ξ_α(h)⁻¹)` with `δ` half the sum of the positive
  roots, is defined, by the same Remarks, only when `G` has a realization in which `δ` is
  analytically integral, so that `ξ_δ` is a well-defined exponential on `H_j` (for
  instance when `G` lies in a simply connected complexification). Then
  `|ξ_δ(h)|² = ∏_{α > 0} |ξ_α(h)|` and
  `|D_{H_j}(h)|² = ∏_{α > 0} |ξ_α(h)| |1 − ξ_α(h)⁻¹|²` is the product above. The statement
  uses the determinant, which needs no such hypothesis.
- The statement is for all `μ`-integrable `f`, as in the design note. The passage from
  compactly supported continuous `f` to integrable `f` is the change of variables through
  the covering map together with the Fubini–Tonelli theorem, which also gives the
  absolute convergence.

### Scope

The statement assumes connected real points, the scope that the design note fixes for
WP14. Under inner type alone a Cartan subgroup `H` need not be abelian, `g ↦ f(g h g⁻¹)`
is then not right-`H`-invariant for `h` not central in `H`, and the inner integral over
`⁰G/H` is not defined (the design note's Scope paragraph for WP14).

# Uniform bound for elliptic orbital integrals of the Schwartz majorant on GL_n

Lean module: `Langlands.BaseChange.EllipticSchwartzOrbitalUniformBoundStatement`. The file states
the proposition `EllipticSchwartzOrbitalUniformBoundStatement.{u}` and does not prove it.

## The statement

Let `F : Type u` be a nonarchimedean local field of characteristic zero, `0 < n`,
`G = GL_n(F)` (`GeneralLinear n F`) with center `Z`, and give `G ⧸ Z` its Borel σ-algebra
(`centralQuotientMeasurableSpace`). Write `Ξ = minorSphericalWeight F n` and
`σ = matrixHeight F n` (module `Langlands.BaseChange.GeneralLinearSchwartzWeights`). For every
Haar measure `μ` on `G ⧸ Z` and every regular elliptic `γ` (`IsRegularElliptic`: characteristic
polynomial separable and irreducible) there are

- a real number `r`,
- an open set `U ⊆ G` containing `γ`,
- a finite `B : ENNReal`,

such that for every `x ∈ U`

`∫⁻_{G/Z} Ξ(g x g⁻¹) (1 + σ(g x g⁻¹))^(-r) dμ(gZ) ≤ B`.

The integrand is written at the representative `Quotient.out q` of `q = gZ`. Central elements
commute with `x`, so `g x g⁻¹` depends only on `gZ`. The power is a real power of the positive
number `1 + σ`. The integral is a lower Lebesgue integral of the nonnegative values
`ENNReal.ofReal (Ξ (1 + σ)^(-r))`.

## Source

Laurent Clozel, *Invariant harmonic analysis on the Schwartz space of a reductive p-adic group*,
in Barker and Sally (eds.), *Harmonic Analysis on Reductive Groups*, Progr. Math. 101,
Birkhäuser (1991), §2, Literature ID
`provided-698170812a35ff43dbc4156af9f67a8384f95d97d5836529575e646643af617b` (PDF page = printed
page + 11).

- Printed p. 102: `Ξ` is Harish-Chandra's spherical function and `‖z‖` is the distance on `G`
  denoted `σ(z)` by Silberger.
- Corollary 2, printed p. 106: for a Cartan subgroup `T ⊂ G` there is `N ≥ 0` with
  `sup_{γ ∈ T_reg} |D(γ)|^{1/2} ∫_{T\G} Ξ(g⁻¹ γ g) (1 + ‖g⁻¹ γ g‖)^{-N} dg/dt < ∞`.

Clozel proves Corollary 2 from two inputs on printed pp. 104–106. The first is Harish-Chandra's
argument, which gives convergence for almost every regular element. The second is Proposition 1,
a uniform germ expansion near a semisimple point that rests on Howe's finiteness theorem on the
group (Theorem 1, printed p. 103).

## Relation to Corollary 2

The proposition is a derived form of Corollary 2 for `GL_n`, at a regular elliptic point. Let
`T` be the centralizer of `γ`. It is an elliptic torus, so `T / Z` is compact.

- **Weights.** Clozel's `‖·‖` is Silberger's `σ`. For the standard embedding of `GL_n` it is
  the logarithm to base `q` of `max(entryNorm y, entryNorm y⁻¹)`, where `q` is the residue
  cardinality. The Lean `σ = matrixHeight F n` is the natural logarithm of the same quantity,
  so `σ = (log q) ‖·‖` and `(1 + σ)^(-N) ≤ max(1, 1 / log q)^N (1 + ‖·‖)^(-N)`. The Markdown of
  `Langlands.BaseChange.GeneralLinearSchwartzWeights` explains, through Waldspurger's
  Lemma II.1.1 and the Cartan decomposition, why `Ξ` is at most a constant times
  Harish-Chandra's spherical function. A bound of Corollary 2 with exponent `N` therefore gives
  the bound above with `r = N`.
- **Measures.** Since `T / Z` is compact, an integral over `G / Z` is a positive multiple of the
  integral over `G / T`. Inversion `g ↦ g⁻¹` exchanges `G / T` and `T \ G`.
- **Neighbourhood.** The discriminant `|D|` is bounded below by a positive constant on a compact
  neighbourhood `V` of `γ` in `T_reg`. The conjugation map `(k, t) ↦ k t k⁻¹` is submersive at
  `(1, γ)`, so the conjugates of the points of `V` by a small compact open subgroup `K'` fill a
  neighbourhood `U` of `γ`. Moving `x = k t k⁻¹` to `t` changes the integral over `G / Z` only by
  the right translation `gZ ↦ gkZ`, which preserves `μ`.

Corollary 2 is stated with a supremum over all of `T_reg`. The proposition records only the
local, uniform bound near `γ`, and `U` may depend on `γ`.

# Finite orbital integrals of the Schwartz majorant near a regular elliptic element of GL_n

Lean module: `Langlands.BaseChange.EllipticSchwartzOrbitalNearbyFinitenessStatement`. The file
states the proposition `EllipticSchwartzOrbitalNearbyFinitenessStatement.{u}` and does not prove
it.

## The statement

Let `F : Type u` be a nonarchimedean local field of characteristic zero, `0 < n`,
`G = GL_n(F)` (`GeneralLinear n F`) with center `Z`, and give `G ⧸ Z` its Borel σ-algebra
(`centralQuotientMeasurableSpace`). Write `Ξ = minorSphericalWeight F n` and
`σ = matrixHeight F n` (module `Langlands.BaseChange.GeneralLinearSchwartzWeights`). For every
Haar measure `μ` on `G ⧸ Z` and every regular elliptic `γ` there is a real `r` with the following
property. Every open set `U ∋ γ` contains an `x` with

`∫⁻_{G/Z} Ξ(g x g⁻¹) (1 + σ(g x g⁻¹))^(-r) dμ(gZ) < ∞`.

The integrand is written at the representative `Quotient.out q` of `q = gZ`, as a lower Lebesgue
integral of the nonnegative values `ENNReal.ofReal (Ξ (1 + σ)^(-r))`.

## Source

Laurent Clozel, *Invariant harmonic analysis on the Schwartz space of a reductive p-adic group*,
in Barker and Sally (eds.), *Harmonic Analysis on Reductive Groups*, Progr. Math. 101,
Birkhäuser (1991), §2, Literature ID
`provided-698170812a35ff43dbc4156af9f67a8384f95d97d5836529575e646643af617b` (PDF page = printed
page + 11).

- Printed p. 102: `Ξ` is Harish-Chandra's spherical function and `‖·‖` is the distance on `G`
  denoted `σ` by Silberger.
- Proof of Theorem 2, printed p. 104: "the argument of Harish-Chandra [15, §4.7] first shows
  that, for `N` large, we have `∫_{O_γ} Ξ (1 + ‖ ‖)^{-N} < ∞` for almost all `γ`", the reference
  `[15]` being Silberger's *Introduction to Harmonic Analysis on Reductive p-adic Groups*
  (1979). The proof of Corollary 2, printed p. 106, recalls this convergence for almost all
  regular `γ`.

A. J. Silberger, *Introduction to harmonic analysis on reductive p-adic groups*, Princeton
University Press (1979), §4.7, Literature ID `silberger-1979-harmonic-analysis` (PDF page =
printed page + 6).

- Printed p. 197: a Cartan subgroup `Γ` is elliptic when `Γ / Z` is compact, `Z` the split
  component of `G`. `G_e` is the open set of regular elements lying in an elliptic Cartan
  subgroup, and `φ_e` is its characteristic function. Theorem 4.7.1 reads
  `∫_K φ_e(x k) dk ≼ Ξ(x)` (`x ∈ G`). Printed p. 198: for a Cartan subgroup `Γ` and `γ ∈ Γ'`,
  `F_f^{G/Γ}(γ) = |D(γ)|^{1/2} ∫_{G/Γ} f(x γ x⁻¹) dx*`, together with Weyl's integration formula.
- Proof of Corollary 4.7.2, printed pp. 198–199: by Theorem 4.7.1, the integral
  `∫_G Ξ(x) (1 + σ(x))^{-r} φ_e(x) dx`, that is, the integral of `Ξ (1 + σ)^{-r}` over `G_e`, is
  finite for `r` large.
- Corollary 4.7.3, printed p. 199: for an elliptic Cartan subgroup `Γ` and `f` in the Schwartz
  space, `F_f(γ)` is defined for almost all `γ ∈ Γ'`. The proof writes the integral of `|f|` over
  the conjugates of `Γ'` as `∫_{Γ'} |D(γ)|^{1/2} F_{|f|}^{G/Γ}(γ) dγ` (Fubini). The same
  argument, applied to the nonnegative majorant `Ξ (1 + σ)^{-r}` and the finite integral of
  Corollary 4.7.2, gives finite orbital integrals of the majorant at almost every `γ ∈ Γ'`.

## Relation to the source

The proposition is a weak form of this almost-everywhere convergence for `GL_n`, near a regular
elliptic `γ`, with centralizer `T`.

- The integrand is bounded by a constant times Clozel's. Clozel's `‖·‖` is Silberger's `σ`,
  for the standard embedding of `GL_n` the logarithm to base `q` of
  `max(entryNorm y, entryNorm y⁻¹)`; the Lean `σ = matrixHeight F n` is its natural logarithm,
  so `(1 + σ)^(-r) ≤ max(1, 1 / log q)^r (1 + ‖·‖)^(-r)` for `r ≥ 0`. The Markdown of
  `Langlands.BaseChange.GeneralLinearSchwartzWeights` explains why `Ξ` is at most a constant
  times Harish-Chandra's spherical function. Since `T / Z` is compact,
  an integral over `G / Z` is a positive multiple of the orbital integral over `G / T`.
- A neighbourhood `U` of `γ` contains a neighbourhood of `γ` in `T_reg`, which has positive Haar
  measure in `T`. Convergence for almost every regular element therefore gives a point `x ∈ U` of
  finite integral.

The proposition asserts only the existence of such points, not their density or the bound
uniformly in `x`.

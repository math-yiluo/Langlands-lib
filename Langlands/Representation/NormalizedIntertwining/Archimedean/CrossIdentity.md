# The identity theorem for archimedean meromorphic families

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.CrossIdentity`, namespace
`Langlands.NormalizedIntertwining.Archimedean`, for `GL_N(F)` with `F = ℝ` or `ℂ` in the setting
of `Archimedean.Basic`: `I(π, s)` is the `(𝔤, K)`-module `inducedKFinite π s` of the block
induction, and a `MeromorphicFamily π π' θ θ'` presents a family of maps
`I(π, θ t) → I(π', θ' t)`, `t ∈ ℂ^ι`, by an entire denominator `den`, numerators `num t`, and a
chart numerator on the fixed compact chart (functions on `K × M`) that is entire in `t` at every
input and every point of `K × M`.

## Statement

`MeromorphicFamily.cross_eq_of_eqOn_open`: let `P`, `Q` be two such presentations, with the same
parameter maps `θ`, `θ'`, and `U ⊆ ℂ^ι` a nonempty open set. If
`P.den t • Q.num t = Q.den t • P.num t` for every `t ∈ U`, then this holds for every `t ∈ ℂ^ι`.

So the cleared identity between two presentations, which says that they present the same family
wherever both denominators are nonzero, propagates from any nonempty open set of parameters to
all of them. This is the identity theorem of several complex variables, transported to families
of operators through the compact picture.

## Proof

- `compactRestriction_smul_num`: on compact pictures, `c • P.num t` acts as
  `c • P.chartNumerator t` (linearity of `compactRestriction` and the field `chart` of the
  presentation).
- `chart_cross_eq_of_eqOn_open`: fix `t₁`, `f₁ ∈ I(π, θ t₁)` with compact picture `φ`, and
  `k ∈ K`, `m ∈ M`. The function
  `G(z) = P.den z · (Q.chartNumerator z φ)(k, m) − Q.den z · (P.chartNumerator z φ)(k, m)`
  is differentiable on `ℂ^ι`. For `z ∈ U`, the vector `changeExponents B π (θ t₁) (θ z) f₁` of
  `I(π, θ z)` (multiplication by `∏_i |det m_i|^{θ(z)_i − θ(t₁)_i}`, module
  `Archimedean.CompactWeights`) has the same compact picture `φ`
  (`compactRestriction_changeExponents`); applying the compact picture to the hypothesis at `z`
  on this vector gives `G(z) = 0`. A differentiable function on `ℂ^ι` that is not identically
  zero has a dense set of nonzeros (`dense_ne_zero_of_differentiable`, module
  `Archimedean.EntireDensity`, which restricts to complex lines and uses the one-variable
  identity theorem), so `G` vanishes everywhere. Hence
  `P.den t • Q.chartNumerator t φ = Q.den t • P.chartNumerator t φ` for every `t`.
- `cross_eq_of_eqOn_open`: at any `t` and `f ∈ I(π, θ t)`, the compact pictures of
  `(P.den t • Q.num t) f` and `(Q.den t • P.num t) f` are the two sides of the previous identity
  for `t₁ = t`, `f₁ = f`; compact restriction is injective on `I(π', θ' t)`
  (`compactRestriction_injective`, module `Archimedean.CompactRestriction`, from the Iwasawa
  decomposition `GL_N(F) = P K`), so the two maps agree on `f`.

The families in question are those of Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*,
Ann. Sci. ÉNS 22 (1989), §I.1, printed p. 607 (`moeglin-waldspurger-1989-residual-spectrum`):
the intertwining operators `M(σ, π, s)` and `N(σ, π, s)` depend meromorphically on `s ∈ ℂ^m`. The
module records the uniqueness principle used whenever two descriptions of such a family are
compared: agreement on a nonempty open set of parameters implies agreement everywhere.

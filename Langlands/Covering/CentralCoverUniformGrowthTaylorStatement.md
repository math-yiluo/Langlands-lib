# Taylor coefficients in the Fréchet spaces of uniform moderate growth on a covering

The module `Langlands.Covering.CentralCoverUniformGrowthTaylorStatement` states one proposition,
`Langlands.Covering.CentralCover.CoverUniformGrowthTaylorStatement` (universes `u` for the number
field and `v` for the covering group). The file states it and does not prove it.

## Sources

- J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*, J. Amer.
  Math. Soc. 37 (2024), registered as `bernstein-lapid-2024-meromorphic-continuation-eisenstein`.
  §3.1, journal p.192: a function `f` from an open subset of `ℂⁿ` to a locally convex space `V` is
  called holomorphic when `s ↦ ⟨μ, f(s)⟩` is holomorphic for every continuous linear form `μ`. If
  the closed absolutely convex hull of every compact subset of `V` is compact (for instance if
  `V` is a Fréchet space), then `f` is holomorphic exactly when it has a convergent power series
  expansion in `V` around every point (Théorème 1 of the paper of Grothendieck cited there as
  MR0058865). §7.1 ("Functions of uniform moderate growth", pp.210–211), for the linear group:
  for a fixed growth exponent and a fixed open compact level, the smooth right-invariant
  functions of uniform moderate growth form a Fréchet space; when the level varies, §7.1 uses
  the inductive limit of these Fréchet pieces.

## The statement

The data are a number field `F`, an affine group scheme `G` over `F`, a topological group `E`, a
smooth atlas (`hsmooth : SmoothOfRelativeDimension d G.X.hom` with its commutator datum `hcalc`),
a closed matrix embedding `rho` of positive size `N`, a homomorphism `π : E →* G(𝔸_F)`, a
homomorphism `σ` from the rational points into `E`, an exponent `R : ℝ` and a subgroup `L` of
`E`. Assume `π` is a finite central covering (`IsFiniteCentralCovering π`) and `L` has finite
level (`IsFiniteLevelSubgroup π L`). Write `𝔉` for the space
`UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L` of the module
`Langlands.Covering.CentralCoverAutomorphicForms`, with the topology of
`Langlands.Covering.CentralCoverUniformGrowthFrechetInstances`: the right `L`-invariant
functions on `σ(G(F)) \ E` whose derivatives by every element of the enveloping algebra are
bounded by a multiple of `‖π e‖^R`.

The statement: let `U ⊆ ℂ` be open and `f : ℂ → 𝔉` be such that `t ↦ ℓ (f t)` is complex
differentiable on `U` for every continuous linear form `ℓ : 𝔉 →L[ℂ] ℂ`. Then for every `n : ℕ`
and every `z ∈ U` there is `w : 𝔉` with

`ℓ w = iteratedDeriv n (fun t => ℓ (f t)) z` for every continuous linear form `ℓ`.

So `w` is the `n`-th derivative of `f` at `z`, taken in `𝔉`.

## Mathematical origin

The space `𝔉`, with a fixed exponent `R` and a fixed finite-level subgroup `L`, is the analogue on
the covering of one Fréchet piece of Bernstein–Lapid §7.1. By §3.1, once the closed absolutely
convex hull of every compact subset of `𝔉` is compact (for instance when `𝔉` is complete, hence
Fréchet), a weakly holomorphic curve `f` has a convergent power series expansion in `𝔉` around
`z`; its coefficients times `n!` are the vectors `w`. The file does not prove this compactness
property for `𝔉`; the statement is the resulting Taylor implication. Every continuous linear
form commutes with the expansion, which gives the displayed identity. Only the existence of the
derivatives is stated, which is all that is used for holomorphic families of automorphic forms:
the module `Langlands.Covering.KazhdanPatterson.KPEisensteinLocalRegularizationReduction` applies
it to the restriction of a weakly holomorphic function of several variables to a complex line.

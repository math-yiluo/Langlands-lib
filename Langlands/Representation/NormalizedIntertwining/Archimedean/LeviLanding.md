# Landing of numerators on flat sections

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.LeviLanding`.

Let `F` be `ℝ` or `ℂ` (any `RCLike` field). The module collects three facts used to continue
identities between intertwining operators analytically in the parameter.

## Main statements

- `isOpen_inversionCone σ c` and `inversionCone_nonempty σ c`: for a permutation `σ` of
  `{0, …, n-1}` and `c ∈ ℝ`, the cone `{s ∈ ℂ^n | Re(s_i - s_j) > c for all (i, j) ∈ inv(σ)}`
  (the cone of `IsUnnormalizedPresentation`) is open and nonempty.
- `apply_eq_compactRestriction_one f k`: for `f ∈ I(π, s)_K` and `k ∈ K`, `f(k)` is the value of
  the compact picture `compactRestriction f` at `(k, 1)`.
- Let `π̃`, `π̃'` be blocks of the singleton shape `singletons N` consisting of character blocks:
  `χ̃_p`, `χ̃'_p` are characters of `GL_1(F)` with `v(g) = χ̃_p(g) v(1)` for every `v` in block `p`
  of `π̃` and `χ̃_p` in that block (and the same for `π̃'`). Let `P` be a meromorphic presentation
  (`MeromorphicFamily`) of maps `I(π̃, t) → I(π̃', θ'(t))`, `t ∈ ℂ^N`. Write `h̃` for the Borel flat
  weight (`borelFlatWeight`) and `shift u v : I(·, u)_K → I(·, v)_K`, `f ↦ h̃_{v - u} f`, for its
  flat identifications (`FlatWeight.shift`, module `PrincipalSeriesKPicture`).
  - `landing … P u₀ t : I(π̃, u₀)_K →ₗ I(π̃', 0)_K` is `shift θ'(t) 0 ∘ num(t) ∘ shift u₀ t`.
  - `num_shift_coe`: as functions, `num(t)(shift u₀ t f₀) = h̃_{θ'(t)} · landing u₀ t f₀`.
  - `differentiable_landing … P u₀ Λ f₀`: for every linear functional `Λ` on `I(π̃', 0)_K` and
    every `f₀ ∈ I(π̃, u₀)_K`, the function `t ↦ Λ(landing u₀ t f₀)` is entire on `ℂ^N`.

## Proofs

The cone is a finite intersection of open half-spaces (`isOpen_biInter_finset`). It contains
`s_i = (|c| + 1) σ(i)`, since `σ(i) ≥ σ(j) + 1` on an inversion `(i, j)`.

`apply_eq_compactRestriction_one`: the compact picture at `(k, m)` is
`inducingCharacter(m)⁻¹ f(m k)`, and at `m = 1` this is `f(k)`.

`num_shift_coe`: `shift 0 θ'(t) ∘ shift θ'(t) 0` is the identity (`shift_shift`, `shift_self`),
and `shift 0 θ'(t)` multiplies by `h̃_{θ'(t)}`.

`differentiable_landing` applies `exists_landing` (module `PrincipalSeriesContinuation`) to
`Φ(t) = kRestriction ∘ landing u₀ t`, the restrictions to `K` of the landing. The inputs are:

- entire coefficients: `h̃` is `1` on `K` (`kRestriction_shift`), so `Φ(t) v (k)` is the value of
  `num(t)(shift u₀ t v)` at `k`. By `apply_eq_compactRestriction_one` and the chart property of
  `P`, this is `chartNumerator(t)(compactRestriction (shift u₀ t v))(k, 1)`. The shift does not
  change compact pictures (`compactRestriction_shift`), so this is
  `chartNumerator(t)(compactRestriction v)(k, 1)`, entire in `t`;
- equivariance `Φ(t) v (k) = Φ(t) (k · v) (1)`: the shifts and `num(t)` commute with `K`
  (`shift_inducedRep`, and `num(t)` is a map of `(𝔤, K)`-modules);
- finiteness: the `K`-translates of a `K`-finite vector span a finite-dimensional subspace.

The subspace `R` is the image of `kRestriction` on `I(π̃', 0)_K`, which contains every `Φ(t) v`.
Restriction to `K` is injective on inductions of character blocks (`kRestriction_injective`), so
`Λ` corresponds to a functional on `R`. Then `exists_landing` gives that `t ↦ Λ(landing u₀ t f₀)`
is entire.

# Removable singularities of weakly holomorphic quotients

Let `V` be a complex topological vector space. A map into `V` is weakly
holomorphic on an open set when every continuous linear form composed with it
is holomorphic there; this is the notion `IsHolomorphicOn` of
`Langlands.Analysis.Meromorphic.AnalyticSystems` (Bernstein–Lapid §3.1).
Throughout, two hypotheses on `V` and on a family of observations are fixed:

- `htaylor` (**Taylor coefficients**): for every weakly holomorphic curve
  `f : ℂ → V` on an open set `U`, every `n` and every `z ∈ U`, some vector
  `w ∈ V` satisfies `ℓ(w) = (ℓ ∘ f)^{(n)}(z)` for all continuous linear forms
  `ℓ`. For the uniform growth Fréchet spaces of a finite central covering this
  is `coverUniformGrowthTaylor` of `Langlands.Covering.CentralCoverUniformGrowthTaylor`.
- `hsep` (**separating observations**): a family `obs i` of continuous linear
  forms on `V` separates points, `(∀ i, obs i w = 0) → w = 0`.

The module shows that a quotient `num / den` of a weakly holomorphic family by
a scalar holomorphic function is weakly holomorphic where `den` has nonzero
germ, provided the observations of `num` are divisible by `den`; and it uses
this to enlarge the domain of holomorphy of a meromorphic function whose
observations extend holomorphically. This is the vector-valued removable
singularity argument behind the continuation of smooth Eisenstein series in
Fréchet spaces: scalar observations, such as values at points or compact
averages, determine the continuation, and their holomorphy removes the
singularities of the vector-valued family.

## Division on a complex line

- `analyticallyDividesAt_of_observations`: on an open `U ⊆ ℂ`, let `f` be a
  weakly holomorphic curve and `den` analytic at `z ∈ U` with finite order `m`.
  If `den` divides every observation `obs i ∘ f` at `z`, it divides every
  `test ∘ f` for a continuous linear form `test`. Divisibility by `den` means
  that the order at `z` is at least `m`, that is, the derivatives of order
  `k < m` vanish at `z`. For each such `k`, `htaylor` gives a vector `w` whose
  value under every form is the `k`-th derivative of that form along `f`; all
  observations of `w` vanish, so `w = 0` by `hsep`, and the `k`-th derivative
  of `test ∘ f` is `test(w) = 0`.

## Division in several variables

From here on `E` is a finite-dimensional complex normed space.

- `exists_weaklyHolomorphic_of_mul_eq_observation`: let `num : E → V` be weakly
  holomorphic on an open `U`, `den` holomorphic on `U` and not identically zero
  near `s₀ ∈ U`, and `Φ(·) i` holomorphic on `U` with
  `obs i (num s) = den s · Φ s i` on `U`. Then on an open neighbourhood `W ⊆ U`
  of `s₀` there is a weakly holomorphic `v` with `obs i (v s) = Φ s i` and
  `den s • v s = num s`.

  Proof. `exists_open_division_circle` of
  `Langlands.Analysis.SeveralComplex.HolomorphicSliceDivision` gives a direction
  `u`, a radius `r < 2` and an open `W ∋ s₀` such that for `s ∈ W` the complex
  line `t ↦ s + t u`, `|t| < 2`, stays in `U` and `den` has no zero on the
  circle `|t| = r`. On each such line `den` has finite order at every point of
  the disc (it does not vanish at `t = r`), and by the one-variable result it
  divides every `test ∘ num` along the line. For each form `test`, the circle
  integral `circleDivision den (test ∘ num) u r` is holomorphic on `W`
  (`differentiableOn_circleDivision`) and satisfies
  `den s · circleDivision den (test ∘ num) u r s = test(num s)` for `s ∈ W`
  (`mul_circleDivision_eq`). It is therefore the holomorphic extension of the
  scalar quotient `test(num s) / den s` through the zeros of `den` in `W`, and
  equals that quotient where `den s ≠ 0`. The vector `v(s)` is built
  pointwise: with `k` the order of `den` along the line through `s` at `t = 0`,
  `htaylor` gives a vector whose forms are the `k`-th derivatives of
  `test(num(s + t u))` at `0`, and `v(s)` is that vector divided by the `k`-th
  derivative of `den(s + t u)` at `0`. Whenever
  `test(num(s + t u)) = den(s + t u) · χ(t)` near `0` with `χ` analytic, the
  Leibniz rule at a zero of exact order `k`
  (`iteratedDeriv_eq_mul_of_analyticOrderAt_eq` of
  `Langlands.Automorphic.GroupSchemeUniformGrowthRemovableSingularity`) gives
  `test(v s) = χ(0)`. Applied to `χ = Φ(s + t u) i` this gives the
  observations of `v`; applied to the circle quotient it shows that
  `test ∘ v` equals the holomorphic function `circleDivision den (test ∘ num) u r`
  on `W`, so `v` is weakly holomorphic. Finally `den s • v s - num s` has zero
  observations and vanishes by `hsep`.

## Meromorphic functions on open subsets of `ℂⁿ`

Meromorphy is `IsMeromorphicOn` of
`Langlands.Analysis.Meromorphic.AnalyticSystems` (Bernstein–Lapid §3.1), for
functions on an open subset `W` of `ℂⁿ` regarded as a manifold; `D ⊆ W` is the
open dense domain of holomorphy.

- `IsMeromorphicOn.exists_weaklyHolomorphic_of_observations`: let `f` be
  meromorphic on `W` with domain `D`, `Ω` open, `Φ(·) i` holomorphic on `Ω`, and
  `obs i (f t) = Φ t i` for `t ∈ D ∩ Ω`. Near every `s₀ ∈ W ∩ Ω` there are an
  open `W' ⊆ W ∩ Ω` and a weakly holomorphic `v` on `W'` with observations
  `Φ(·) i` that agrees with `f` on `D ∩ W'`. The local data of meromorphy at
  `s₀` give a connected open `W₀`, a scalar `g` not identically zero and a
  weakly holomorphic `h` with `g • f = h` on `D ∩ W₀`; they are extended from
  the subtype to `ℂⁿ` by `extendOpens`
  (`Langlands.Analysis.Meromorphic.CoordinateGluing`). The identity
  `obs i ∘ h = g · Φ(·) i` holds on the dense subset `D ∩ W₀ ∩ Ω` of
  `W₀ ∩ Ω` and hence on `W₀ ∩ Ω` by continuity. By the identity theorem on
  the connected set `W₀`, `g` has a nonzero germ at `s₀`: it is not identically
  zero on any neighbourhood of `s₀`, although it may vanish at `s₀` itself (as
  `g(z) = z` does at `z = 0`). The previous result applied
  to `num = h` and `den = g` gives `v`; agreement with `f` on `D` follows from
  `hsep`.
- `IsMeromorphicOn.hasLocalDenominators_of_eqOn`: if `μ` is a continuous linear
  form and `Ψ` a scalar function with `μ (f t) = Ψ t` on the domain of
  holomorphy of a meromorphic `f`, then `Ψ` has local denominators on `W`
  (`HasLocalDenominators` of `Langlands.Analysis.Meromorphic.ContinuationUniqueness`)
  and is holomorphic on `W ∩ D`. The denominators are those of `f`, and the
  numerators are `μ` composed with those of `f`.
- `hasLocalDenominators_univ_of_forall_opens`: local denominators and
  holomorphy of a scalar function given on an open neighbourhood of every point
  of `ℂⁿ` glue to local denominators on `ℂⁿ` and holomorphy on `D`.
- `IsMeromorphicOn.exists_isMeromorphicOn_of_observations`: let `f` be
  meromorphic on `W` with domain `D`, `Ω` open and dense, `Φ(·) i` holomorphic on
  `Ω` and `obs i (f t) = Φ t i` for `t ∈ D ∩ Ω`. Then some `f'` is meromorphic
  on `W` with domain of holomorphy `W ∩ Ω`, has observations `Φ(·) i` on
  `W ∩ Ω`, and agrees with `f` on `D ∩ Ω`. On `W ∩ Ω` the value `f'(t)` is the
  unique vector with observations `Φ t i`, which exists by the local result;
  elsewhere `f' = f`. Near each point of `W ∩ Ω`, `f'` agrees with the local
  weakly holomorphic `v` by `hsep`, so it is holomorphic on `W ∩ Ω`. The local
  data of meromorphy of `f` serve for `f'`: `g • f' = h` holds on
  `D ∩ Ω ∩ W₀`, and on the rest of `Ω ∩ W₀` by density of `D` and continuity
  of `g · Φ(·) i` and `obs i ∘ h`, compared observation by observation.

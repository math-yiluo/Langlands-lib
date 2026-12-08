# Taylor coefficients in the uniform-growth Fréchet spaces on a covering

The module `Langlands.Covering.CentralCoverUniformGrowthTaylor` proves
`Langlands.Covering.CentralCover.coverUniformGrowthTaylor :
CoverUniformGrowthTaylorStatement.{u, v}`. This is the statement of
`Langlands.Covering.CentralCoverUniformGrowthTaylorStatement`.

Setting: `π : E → G(𝔸_F)` is a finite central covering, `L` is a finite-level subgroup, and
`f : ℂ → UniformGrowthFrechetSpace … R L` is weakly holomorphic on an open set `U`. Weakly
holomorphic means that `t ↦ ℓ (f t)` is complex differentiable on `U` for every continuous
linear form `ℓ`. The theorem: for every `n` and every `z ∈ U`, there is a vector `w` in the
space with `ℓ w` equal to the `n`-th derivative of `t ↦ ℓ (f t)` at `z`, for every `ℓ`.

## Proof

The proof uses the closedness result of `Langlands.Covering.CentralCoverUniformGrowthClosed`.

1. **Analytic coordinates.** Each weighted derivative coordinate `t ↦ weightedDerivativeCLM a (f t)`
   is a curve in the Banach space `ℓ^∞(E)`. Every continuous linear form composes with it to give
   a holomorphic function. So the curve is analytic in norm
   (`Langlands.Analysis.analyticOnNhd_of_dual_differentiable`).
2. **First derivative.** At `z ∈ U`, the difference quotients `(w - z)⁻¹ • (f w - f z)` therefore
   converge in every coordinate of `UniformGrowthFrechetSpace.derivativeCoordinates`. Each
   quotient lies in the range of these coordinates, and that range is closed
   (`UniformGrowthFrechetSpace.isClosed_range_derivativeCoordinates`). So the limit is the
   coordinate vector of an element `v` of the space.
3. **Weak derivative.** The coordinates induce the topology of the space
   (`UniformGrowthFrechetSpace.isInducing_derivativeCoordinates`). So the difference quotients
   converge to `v` in the space, and every continuous linear form `ℓ` gives
   `HasDerivAt (fun t => ℓ (f t)) (ℓ v) z`.
4. **Higher derivatives.** The `n`-th derivatives come by induction on `n`. The curve of
   `(n-1)`-st weak derivatives is again weakly holomorphic on `U`, because the scalar functions
   `t ↦ ℓ (f t)` are analytic there. Applying the first-derivative step to it gives the `n`-th
   derivatives.

The argument follows the linear-group module `Langlands.Automorphic.GroupSchemeUniformGrowthTaylor`.

## Sources

- J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*, J. Amer.
  Math. Soc. 37 (2024), §3.1, journal p.192: holomorphy of a function into a locally convex space
  is tested by continuous linear forms. For Fréchet spaces it is equivalent to having convergent
  power series expansions. The present theorem is the consequence for Taylor coefficients, in
  the Fréchet spaces of uniform moderate growth of §7.1 transferred to a finite central
  covering.

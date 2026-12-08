# Closedness of the derivative realization of the uniform-growth spaces on a covering

The module `Langlands.Covering.CentralCoverUniformGrowthClosed` works with a covering
`π : E → G(𝔸_F)`, a fixed exponent `R` and a fixed subgroup `L` of `E`. It shows that the
weighted derivatives realize `UniformGrowthFrechetSpace … R L` as a closed subspace of a
product of Banach spaces. All names below are in the namespace `Langlands.Covering.CentralCover`.

## Declarations

- `UniformGrowthFrechetSpace.derivativeCoordinates (hπ : IsCoveringMap π)` is the continuous
  linear map `f ↦ (a ↦ weightedDerivative a f)`. It goes from the space to the product, over the
  complex enveloping algebra of `G(F∞)`, of the spaces `ℓ^∞(E)` of bounded functions on the
  covering. Its coordinate at `a` is `weightedDerivativeCLM a`, the bounded function
  `e ↦ (a f)(e) · ‖π e‖^{-R}`.
- `UniformGrowthFrechetSpace.isInducing_derivativeCoordinates`: this map induces the topology of
  the space. That topology is defined as the coarsest one making every weighted derivative
  continuous.
- `UniformGrowthFrechetSpace.isSmoothFunction`: if `L` is a finite-level subgroup
  (`IsFiniteLevelSubgroup π L`), the function of every element is a smooth function on the
  covering (`IsSmoothFunction`).
- `UniformGrowthFrechetSpace.isClosed_range_derivativeCoordinates`: for a finite central covering
  (`IsFiniteCentralCovering π`) and a finite-level subgroup `L`, the range of
  `derivativeCoordinates` is closed.

## Proof of closedness

Take a point `b` in the closure of the range and a filter of elements `f_i` whose coordinates
converge to `b`. Each derivative of `f_i` (`coverEnvelopingValue`) is its weighted derivative times
the weight `‖π e‖^R`. This weight is continuous because `π` is. So these derivatives converge
locally uniformly on `E` to `g_a := b_a · ‖π ·‖^R`. Several consequences follow:

- Each `g_a` is continuous.
- `g_a` depends additively and homogeneously on `a`.
- `g_1` is left invariant under `σ(G(F))` and right invariant under `L`, as a pointwise limit of
  invariant functions.

The remaining work is to find, at each point `e`, a plot-smooth archimedean slice `h` of `g_1`
with `(a·h)(1) = g_a(e)` for every `a`. This uses three steps.

1. **Local section.** A covering map is a local homeomorphism, so `π` has a continuous section
   `lift` over an open neighbourhood `U` of `1` in `G(F∞)`. It satisfies `lift 1 = 1`, `π (lift x)`
   is the image of `x` in `G(𝔸_F)`, and near `1` in `E` it inverts `π`. Along `x ↦ e · lift x` the following
   hold:
   - every smooth function on the covering pulls back to a smooth function on `U`;
   - the derivative of the pull-back in an invariant direction `X` is the pull-back of the
     derivative along the generator `1 ⊗ X` of the enveloping algebra. On a slice this is the
     action of that generator (`plotSmoothEnvelopingAction_real_generator`).
2. **Smooth limit.** Composition of derivatives is multiplication in the enveloping algebra
   (`coverEnvelopingValue_mul`). So the pulled-back derivatives of `f_i` form a family indexed
   by the enveloping algebra. Differentiating along `X` sends index `a` to `(1 ⊗ X)·a`. The local
   smooth-limit theorem `contMDiffOn_of_tendstoLocallyUniformlyOn_invariantDerivatives`
   (`Langlands.Geometry.Manifold.SmoothGroupUniformLimit`) applies. It gives that the pull-backs
   `k_a` of `g_a` are smooth on `U` and satisfy the same differentiation law.
3. **Slice.** Multiplying `k_1` by a smooth bump function at `1` gives a smooth function `h` on
   `G(F∞)` that agrees with `k_1` near `1`. Since `lift` inverts `π` near the identity, `h` is an
   archimedean slice of `g_1` at `e`. Derivatives in invariant directions depend only on germs.
   So an induction over the enveloping algebra (tensor algebra generators, sums, products,
   scalars) shows that `a·h` agrees with `k_a` near `1`. In particular `(a·h)(1) = g_a(e)`.

These slices give the uniform growth bound for every `a`, with constant `‖b_a‖`. So `g_1` is an
element of the space. Its weighted derivative along `a`, computed on these slices
(`weightedDerivative_apply_of_isArchimedeanSlice`), is `b_a`.

## Provenance

This is a derived closedness result for the analogue on a finite central covering of the
spaces of uniform moderate growth of Bernstein–Lapid (*On the meromorphic continuation of
Eisenstein series*, J. Amer. Math. Soc. 37 (2024), §7.1). It supplies the Fréchet property used
for holomorphic families in §3.1 there. The argument follows the linear-group result
`Langlands.Automorphic.GroupSchemeFunctions.UniformGrowthFrechetSpace.isClosed_range_derivativeCoordinates`.
There, smoothness is tested on the archimedean slices `t ↦ φ(t, s)` of `G(𝔸)`. On the covering
it is tested along the local section `lift` of `π` instead.

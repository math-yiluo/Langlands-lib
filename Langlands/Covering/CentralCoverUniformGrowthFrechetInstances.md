# The Fréchet spaces of uniform moderate growth on a covering

Module `Langlands.Covering.CentralCoverUniformGrowthFrechetInstances` proves
that the seminorm topology on `UniformGrowthFrechetSpace` (module
`Langlands.Covering.CentralCoverAutomorphicForms`) makes it a Hausdorff,
locally convex topological vector space over `ℂ` when `π : E → G(𝔸)` is a
covering map. It also proves that evaluation at a point of `E` is a continuous
linear form. These are the properties the principle of meromorphic
continuation (Bernstein–Lapid Theorem 3.3,
`MeromorphicContinuationHolomorphicStatement`) requires of its target space.

All declarations are in the namespace `Langlands.Covering.CentralCover`. Write
`𝔉` for `UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L`. Its
elements are functions `φ` on `E` with chosen slices `sliceFamily f e` at each
point. Its topology is the coarsest one making every weighted derivative
`weightedDerivative a : 𝔉 → ℓ^∞(E)` continuous:
`e ↦ (a · sliceFamily f e)(1) ‖π e‖^{-R}`, for `a` in the complex enveloping
algebra.

## Slices of sums and multiples

- `IsArchimedeanSlice.add`, `IsArchimedeanSlice.smul`: slices of `φ` and `ψ`
  at `e` add to a slice of `φ + ψ`, and scale to a slice of `c φ`.
- `IsArchimedeanSlice.apply_one`: a slice of `φ` at `e` has value `φ e` at
  `1` (take `y = 1`, `x = 1`).
- `sliceFamily_isArchimedeanSlice`: the chosen slices of an element of `𝔉`
  are slices of its function.

## Weighted derivatives

- `weightedDerivative_apply`: the defining formula above.
- `weightedDerivative_apply_of_isArchimedeanSlice`: for a covering map, the
  same formula holds with any plot-smooth slice in place of the chosen one.
  This is `plotSmoothEnvelopingAction_slice_eq` (module
  `Langlands.Covering.CentralCoverSliceLocality`).
- `weightedDerivative_one_apply`: along the unit, the weighted derivative is
  `φ(e) ‖π e‖^{-R}`. This holds for every homomorphism `π`, by `apply_one`.
- `continuous_weightedDerivative`: each weighted derivative is continuous
  (definition of the topology).
- `weightedDerivativeLinearMap`, `weightedDerivativeCLM`: for a covering map,
  each weighted derivative is complex linear, hence a continuous linear map
  into `ℓ^∞(E)`. The chosen slice of `f + g` and the sum of the chosen slices
  of `f` and `g` are both slices of `f + g`, so they give the same
  derivative. Scalar multiples are handled in the same way.

## Topological vector space structure

The first three results need `π` to be a covering map. They are stated as
theorems, to be installed as local instances.

- `UniformGrowthFrechetSpace.isTopologicalAddGroup`,
  `UniformGrowthFrechetSpace.continuousSMul`,
  `UniformGrowthFrechetSpace.locallyConvexSpace`: the topology is an infimum
  of topologies induced by linear maps into the normed space `ℓ^∞(E)`. Each
  such topology has these properties, and so does their infimum. The real
  structure on `𝔉` is restriction of scalars from `ℂ`.
- `instance : T2Space 𝔉`, for every `π`: the weighted derivative along the
  unit is continuous and injective (`weightedDerivative_one_injective`).
- `UniformGrowthFrechetSpace.evalCLM e`, for every `π`: evaluation
  `f ↦ φ(e)` as a continuous linear form. Its value is `‖π e‖^R` times the
  `e`-th coordinate of the weighted derivative along the unit
  (`toFun_apply_eq_weight_mul`). `UniformGrowthFrechetSpace.evalCLM_apply`
  records its value.
- `UniformGrowthFrechetSpace.toFun_add`, `toFun_smul`, `toFun_injective`:
  the underlying function is additive, homogeneous and injective.

## Provenance

Derived. The construction is that of
`Langlands.Automorphic.GroupSchemeUniformGrowthFrechetInstances` for the
linear group, on the covering. The spaces are the spaces `𝔉^R` of
Bernstein–Lapid §7.1 (registered as
`bernstein-lapid-2024-meromorphic-continuation-eisenstein`), restricted to
right `L`-invariant functions. The covering-map hypothesis replaces the
global slices available on `G(𝔸)`. It is what makes the derivatives
independent of the slice.

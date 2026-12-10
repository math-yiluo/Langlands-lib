# Center-finiteness along holomorphic families on a finite central covering

Let `π : E → G(𝔸)` be a finite central covering, and let `𝔷` be the center of
the complex enveloping algebra of `G(F∞)` (`AdelicEnvelopingCenter`). A smooth
function `φ` on `E` is center-finite (`IsCenterFinite` of
`Langlands.Covering.CentralCoverAutomorphicForms`) when it is annihilated by an
ideal of finite codimension in `𝔷`. The enveloping action on smooth functions on
the covering is `coverEnvelopingValue` of
`Langlands.Covering.CentralCoverEnvelopingAction`.

This module first characterizes center-finiteness by finite-dimensionality of
the span of the functions `z φ`, `z ∈ 𝔷`. It then shows that center-finiteness
propagates along holomorphic families: if `c(λ)` depends holomorphically on
`λ` with values in a space of uniform moderate growth of finite level, and
`c(λ)` is center-finite on an open dense set of parameters, then `c(λ)` is
center-finite wherever the family is holomorphic. This is used for Eisenstein
series and intertwining operators of smooth sections, which are center-finite
for parameters in the region of convergence but whose center-finiteness after
continuation is part of what has to be proved (Bernstein–Lapid,
*On the meromorphic continuation of Eisenstein series*, Theorem 2.3, where the
continued Eisenstein series is an automorphic form).

## Span of central derivatives

For a smooth `φ` (`IsSmoothFunction π φ`):

- `coverEnvelopingValue_add`, `coverEnvelopingValue_smul`: the enveloping
  action is additive and homogeneous in the operator.
- `coverEnvelopingValue_eq_zero_of_eq_zero`: every operator kills the zero
  function.
- `finiteDimensional_span_coverEnvelopingValue_of_isCenterFinite`: if `φ` is
  annihilated by an ideal `J ⊆ 𝔷` of finite codimension, the map
  `z ↦ z φ` factors through `𝔷 / J`, so its range, the span of the
  functions `z φ`, is finite-dimensional.
- `isCenterFinite_of_finiteDimensional_span_coverEnvelopingValue`: conversely
  the annihilator `J = {z | z φ = 0}` is an ideal, since
  `(a z) φ = a (z φ)` (`coverEnvelopingValue_mul` of
  `Langlands.Covering.CentralCoverEnvelopingAction`) and every operator kills
  `0`; `𝔷 / J` is isomorphic to the range of `z ↦ z φ`, which lies in the
  finite-dimensional span.
- `isCenterFinite_iff_finiteDimensional_span_coverEnvelopingValue`: the two
  directions together.

## Spaces of uniform moderate growth

`UniformGrowthFrechetSpace … R L` (`Langlands.Covering.CentralCoverAutomorphicForms`)
is the Fréchet space of continuous functions, left invariant under `σ(G(F))`
and right invariant under `L`, smooth along the archimedean group, all of whose
enveloping derivatives are bounded by a multiple of `‖π x‖^R` (the height of a
closed matrix embedding `ρ`).

- `UniformGrowthFrechetSpace.isSmoothFunction_toFun`: its elements are smooth
  functions on the covering, for a finite-level subgroup `L`.
- `UniformGrowthFrechetSpace.exists_coverEnvelopingValueCLM`: for an operator
  `D` and a point `x`, the map `w ↦ (D w)(x)` is a continuous linear form on
  the space. It is the evaluation at `x` of the weighted derivative
  `weightedDerivativeCLM` of
  `Langlands.Covering.CentralCoverUniformGrowthFrechetInstances`, multiplied by
  the weight `‖π x‖^R`.

## Propagation

- `forall_isCenterFinite_of_frechetGerms`: let `X` be a finite-dimensional
  complex parameter space, `c : X → (E → ℂ)` a family and `D ⊆ X`. Suppose
  that in every linear coordinate system and around every point, `c` is
  represented on `D` by a meromorphic family `f` in some
  `UniformGrowthFrechetSpace … R L` of finite level, holomorphic on the part of
  `D` in the chart. If `c(λ)` is center-finite for all `λ ∈ D ∩ D₁`, with `D₁`
  open and dense in coordinates (`IsOpenDenseInCoordinates`), then `c(λ)` is
  center-finite for all `λ ∈ D`.

Proof. Fix `λ ∈ D`, take coordinates `e` and a germ `f` around `e⁻¹ λ`, and a
ball `B` around `e⁻¹ λ` inside the part of `D` in the chart. For `z ∈ 𝔷` and
`x ∈ E`, the function `s ↦ (z c(e s))(x)` is the continuous linear form of
`exists_coverEnvelopingValueCLM` applied to `f(s)`, hence holomorphic on `B`
(weak holomorphy of `f`, `differentiableOn_extendOpens` of
`Langlands.Analysis.Meromorphic.ContinuationUniqueness`). By the
characterization above, `c(e s)` is center-finite exactly when the span of
`z ↦ z c(e s)` is finite-dimensional. Since `D₁` is open and dense in
coordinates, `B ∩ e⁻¹ D₁` is a nonempty open set on which these spans are
finite-dimensional, and `Langlands.Analysis.finiteDimensional_span_of_holomorphic_family`
(`Langlands.Analysis.HolomorphicFamilyFiniteRank`) extends finite-dimensionality
to the connected ball `B`, in particular to its center.

# Transport of scaled power families and smoothing along topological isomorphisms

This module collects general facts used to move archimedean test functions between two
locally compact groups identified by a topological group isomorphism, for instance a
local Kazhdan–Patterson cover of degree one and the linear group it covers. The first
three statements are formal consequences of the change of variables formula for a
pushforward measure; the last one specialises Harish-Chandra's trace class theorem,
available in the Library as `archimedeanUnitaryTraceClass`, to the smoothing condition
`KPTraceSmoothing` of `Langlands.Covering.KazhdanPatterson.KPTraceIrreduciblePowers`.

## Declarations

Throughout, `G` and `H` are topological groups carrying Borel σ-algebras and
`e : G ≃ₜ* H` is an isomorphism of topological groups.

* `scaledTransport e d f` (definition): for `f : G → ℂ` and a constant `d : ℂ`, the
  function `y ↦ d · f(e⁻¹ y)` on `H`. The lemma `scaledTransport_apply` records this
  formula.
* `isInvInvariant_map_continuousMulEquiv e μ`: if the measure `μ` on `G` is invariant
  under inversion, so is its pushforward `μ.map e` on `H`.
* `KPTraceSmoothing.transport e hf d`: if `f : G → ℂ` satisfies the smoothing condition
  for `μ`, then for every constant `d : ℂ` the function `scaledTransport e d f`, that is
  `y ↦ d · f(e⁻¹ y)`, satisfies the smoothing condition for `μ.map e`. (This statement
  does not use continuity of the group operations.)
* `IsScaledPowerFamily.transport e hF hd`: let `G`, `H` moreover be Hausdorff, locally
  compact and second countable, and let `μ` be a Haar measure on `G`. If `F` is a scaled
  power family for `μ` with scale `a` (`KPArchRadial.IsScaledPowerFamily`: `F 0` is
  continuous, compactly supported and satisfies `F 0 (x⁻¹) = conj (F 0 x)`, and its
  `j`-th positive convolution power is `a^j · F j`), and `d > 0` is real, then
  `j ↦ scaledTransport e d (F j)`, that is `j ↦ (y ↦ d · F j (e⁻¹ y))`, is a scaled
  power family for `μ.map e` with scale `d · a`.
* `kpTraceSmoothing_smoothCompactKernel μ f`: for a number field `F`, any Haar measure
  `μ` on `GL_n(F ⊗ ℝ)` (`InfiniteAdelicGL F n`) and any smooth compactly supported
  kernel `f : SmoothCompactKernel F n`, the function `f` satisfies the smoothing
  condition for `μ`: for every topologically irreducible, isometric, strongly continuous
  representation `π` of `GL_n(F ⊗ ℝ)` on a complex Hilbert space, the operator
  `π(f) = ∫ f(g) π(g) dμ(g)` exists as a trace class operator.

## Proofs

For the inversion invariance, `map e` commutes with `map (·⁻¹)` because `e` is a group
homomorphism, so `(μ.map e).inv = (μ.inv).map e = μ.map e`.

For `KPTraceSmoothing.transport`, given a representation `π` of `H` with the required
properties, the composite `π ∘ e` is an isometric, strongly continuous and topologically
irreducible representation of `G` (an `e`-invariant closed subspace is a `π`-invariant one,
since `e` is surjective). The smoothing hypothesis for `f` gives a trace class operator
`Y` with `Y x = ∫ f(g) π(e g) x dμ(g)`. The operator `d · Y` is trace class
(`isTraceClass_smul`), and the change of variables `y = e g` for the pushforward measure
(`integral_map_equiv`) identifies `d · Y x` with `∫ d f(e⁻¹ y) π(y) x d(μ.map e)(y)`.

For `IsScaledPowerFamily.transport`, `μ.map e` is a Haar measure on `H`
(`ContinuousMulEquiv.isHaarMeasure_map`). Continuity, compact support (composition with the
homeomorphism `e⁻¹`) and the conjugation symmetry (`e⁻¹` commutes with inversion and `d`
is real) are immediate. The power identity is proved by induction on `j` using the
recursion `positiveConvolutionPower_succ`: after the change of variables `y = e g` the
convolution of the transported functions equals `d² · (d a)^j` times the convolution of
`F 0` and `F j` at `e⁻¹ y`, which is `a · F (j+1)` by `IsScaledPowerFamily.convolution`;
collecting powers gives `(d a)^{j+1} · d · F (j+1) (e⁻¹ y)`.

For `kpTraceSmoothing_smoothCompactKernel`, a representation as in the smoothing condition
is an irreducible unitary representation in the sense of
`IsIrreducibleUnitaryRepresentation`: an isometric linear operator preserves inner
products (polarisation, via the linear isometry built from `π g`), and the action map
`(g, v) ↦ π(g) v` is jointly continuous. The latter is a private lemma of this module: for
`(g, v)` near `(g₀, v₀)`,
`‖π(g) v − π(g₀) v₀‖ ≤ ‖v − v₀‖ + ‖π(g) v₀ − π(g₀) v₀‖`,
using that `π(g)` is an isometry, and both terms tend to `0` by strong continuity. The
theorem `archimedeanUnitaryTraceClass` then provides the trace class operator `π(f)` with
the required integral formula.
